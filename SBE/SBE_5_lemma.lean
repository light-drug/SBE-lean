import SBE.SBE_3
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stability analysis, Section 5 up to (but excluding) Proposition 5.8

Pan, Cai and Xiong, IMEX-DG-FD-P for the semiconductor Boltzmann equation.
The indexing and quadrature are those of Section 3. Use a polynomial representative
on each closed cell for traces, and the broken L2 inner product for weak tests.
A periodic face is indexed by the cell on its left, including the last-to-first face.

* Energy - Definition 5.1 and the iteration in (5.1)
* DG - Lemmas 5.2 and 5.3 (both alternating fluxes)
* Field - Lemma 5.4
* Inverse - Lemmas 5.5 and 5.6
* ContinuousEnergy - notation and differential estimates in (5.3)-(5.7)
* Micro - Lemma 5.7, including the cancellation in (5.9)
* Parameters - notation from Table 2
-/

noncomputable section
set_option autoImplicit false

namespace SBE.Section5
open SBE.Section3

-- Real arithmetic shared by the cell estimates and the CFL estimates in Proposition 5.8.
theorem div_le_iff_of_pos {a b c : Real} (hc : 0 < c) : Iff (a / c <= b) (a <= b * c) := by
  field_simp

theorem le_div_iff_of_pos {a b c : Real} (hc : 0 < c) : Iff (a <= b / c) (a * c <= b) := by
  field_simp

theorem mul_div_cancel_real (x : Real) {d : Real} (hd : Ne d 0) : d * (x / d) = x := by
  field_simp

/-- The L2 direct sum of the cell polynomial spaces from Section 3. -/
abbrev Vh {nx : Nat} (X : Spatial.Mesh nx) (k : Nat) :=
  PiLp 2 (fun i => (Spatial.polySpace X k i : Type))

/-- The cutoff hypothesis on the continuous microscopic component, at a fixed time.
The discrete boundary condition is imposed separately on the two velocity fluxes. -/
def VelocityCutoff {nv : Nat} (V : Velocity.Grid nv) (g : Real -> Real -> Real) : Prop :=
  forall x v, V.vmax <= abs v -> g x v = 0

end SBE.Section5

namespace SBE.Section5.Energy
open SBE.Section3.Velocity

/-! ### Definition 5.1 -/

variable {nv : Nat} {H : Type*} [NormedAddCommGroup H]

/-- Squared discrete microscopic norm. Take H = Vh X k and M = Discrete.modified V theta. -/
def microSq (V : Grid nv) (M : Values nv) (g : Fin nv -> H) : Real :=
  Finset.univ.sum fun j => weight V j * norm (g j) ^ 2 * Inv.inv (M j)

def energy (V : Grid nv) (M : Values nv) (mu eps sigma_s dt : Real)
    (rho : H) (g : Fin nv -> H) : Real :=
  norm rho ^ 2 + eps ^ 2 * microSq V M g + (1 - mu) * sigma_s * dt * microSq V M g

theorem energy_nonneg (V : Grid nv) {M : Values nv} (hM : forall j, 0 < M j)
    {mu sigma_s dt : Real} (h_mu : Membership.mem (Set.Icc (0 : Real) 1) mu)
    (h_sigma_s : 0 <= sigma_s) (ht : 0 <= dt)
    (eps : Real) (rho : H) (g : Fin nv -> H) : 0 <= energy V M mu eps sigma_s dt rho g := by
  have hg : 0 <= microSq V M g := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hv_pos V).le (sq_nonneg _)) (inv_nonneg.mpr (hM j).le)
  have := sub_nonneg.mpr h_mu.2
  unfold energy
  positivity

/-- Equation (5.1) only concerns steps whose right endpoint lies in [0,T]. -/
def Growth (E : Nat -> Real) (dt C T : Real) : Prop :=
  forall n : Nat, (n + 1 : Real) * dt <= T ->
    And (E (n + 1) <= (1 + C * dt) * E n)
      ((1 + C * dt) * E n <= Real.exp (C * T) * E 0)

/-- Iterate the one-step estimate. Only the initial energy needs a sign assumption. -/
theorem growth_of_step {E : Nat -> Real} {dt C T : Real} (ht : 0 < dt) (hC : 0 < C)
    (h_0 : 0 <= E 0) (step : forall n : Nat, (n + 1 : Real) * dt <= T ->
      E (n + 1) <= (1 + C * dt) * E n) : Growth E dt C T := by
  have factor : 0 <= 1 + C * dt := by positivity
  have iter (n : Nat) (hn : (n : Real) * dt <= T) :
      E n <= (1 + C * dt) ^ n * E 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      rw [pow_succ', mul_assoc]
      exact (step n hn).trans
        (mul_le_mul_of_nonneg_left (ih (by linarith)) factor)
  intro n hn
  refine And.intro (step n hn) ?_
  calc
    _ <= (1 + C * dt) * ((1 + C * dt) ^ n * E 0) :=
      mul_le_mul_of_nonneg_left (iter n (by linarith)) factor
    _ = (1 + C * dt) ^ (n + 1) * E 0 := by rw [pow_succ', mul_assoc]
    _ <= Real.exp (C * dt) ^ (n + 1) * E 0 := by
      apply mul_le_mul_of_nonneg_right _ h_0
      gcongr
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ <= Real.exp (C * T) * E 0 := by
      rw [<- Real.exp_natCast_mul, Nat.cast_succ, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_monotone
        (mul_le_mul_of_nonneg_left hn hC.le)) h_0

/-- A family indexed by discretization. For each mesh, E takes mu, dt and time index n.
Quantifying C *before* the mesh makes independence of both mesh sizes explicit. -/
structure Family (Idx : Type*) where
  hx : Idx -> Real
  hv : Idx -> Real
  E : Idx -> Real -> Real -> Nat -> Real

variable {Idx : Type*}

/-- The family for actual IMEX solutions. The space and the velocity array can change
with the mesh index i. The arguments of rho i and g i are the time step and time index. -/
def dgFamily {nx nv : Idx -> Nat} (X : forall i, SBE.Section3.Spatial.Mesh (nx i))
    (V : forall i, Grid (nv i)) (k : Nat) (theta eps sigma_s : Real)
    (rho : forall i, Real -> Nat -> Vh (X i) k)
    (g : forall i, Real -> Nat -> Fin (nv i) -> Vh (X i) k) : Family Idx where
  hx i := (X i).hx
  hv i := hv (V i)
  E i mu dt n :=
    energy (V i) (SBE.Section3.Discrete.modified (V i) theta) mu eps sigma_s dt
      (rho i dt n) (g i dt n)

/-- The uniform cap A/C implements dt = O(1/C), with A independent of the mesh. -/
def MeshIndependentStable (F : Family Idx) (mu T : Real) : Prop :=
  And (Membership.mem (Set.Icc (0 : Real) 1) mu) <| And (0 <= T) <|
  Exists fun C : Real => Exists fun A : Real =>
    And (0 < C) <| And (0 < A) <|
    forall (i : Idx) (dt : Real), 0 < dt -> dt <= A / C -> Growth (F.E i mu dt) dt C T

/-- In the conditional case the admissible step is prescribed by tau(hx,hv). -/
def ConditionallyStable (F : Family Idx) (mu T : Real) (tau : Real -> Real -> Real) : Prop :=
  And (Membership.mem (Set.Icc (0 : Real) 1) mu) <| And (0 <= T) <|
  Exists fun C : Real => And (0 < C) <|
    forall i : Idx, And (0 < tau (F.hx i) (F.hv i)) <|
      forall dt : Real, 0 < dt -> dt <= tau (F.hx i) (F.hv i) -> Growth (F.E i mu dt) dt C T

end SBE.Section5.Energy

namespace SBE.Section5.DG
open SBE.Section3 SBE.Section3.Spatial MeasureTheory

/-! ### Lemmas 5.2 and 5.3. Periodic traces and alternating fluxes -/

def traceProduct (u v : Trace) : Trace :=
  Trace.mk (u.minus * v.minus) (u.plus * v.plus)

theorem lemma5_2 (u v : Trace) :
    jump (traceProduct u v) = Spatial.average u * jump v + Spatial.average v * jump u := by
  unfold jump traceProduct Spatial.average
  ring

variable {n : Nat} (X : Mesh n)

-- Index each face by its left cell. At the final face, finRotate wraps to
-- cell 0 and takes the right trace there at the left end of the domain.
def trace (u : Fin n -> Polynomial Real) (i : Fin n) : Trace :=
  Trace.mk ((u i).eval (X.face (i.val + 1)))
    ((u (finRotate n i)).eval (X.face (finRotate n i).val))

inductive Alternating where
  | leftRight
  | rightLeft

def flux : Alternating -> Trace -> Real
  | .leftRight, u => u.minus
  | .rightLeft, u => u.plus

def fluxStar : Alternating -> Trace -> Real
  | .leftRight, u => u.plus
  | .rightLeft, u => u.minus

theorem alternating_jump (s : Alternating) (u v : Trace) :
    jump (traceProduct u v) = flux s u * jump v + fluxStar s v * jump u := by
  rw [lemma5_2]
  cases s <;> simp only [flux, fluxStar, Spatial.average, jump] <;> ring

def volumeTerm (u v : Fin n -> Polynomial Real) : Real :=
  Finset.univ.sum fun i : Fin n =>
    intervalIntegral (fun x => (u i).eval x * (v i).derivative.eval x)
      (X.face i.val) (X.face (i.val + 1)) volume

def Dh (s : Alternating) (u v : Fin n -> Polynomial Real) : Real :=
  -volumeTerm X u v + Finset.univ.sum fun i => flux s (trace X u i) * jump (trace X v i)

def DhStar (s : Alternating) (u v : Fin n -> Polynomial Real) : Real :=
  volumeTerm X u v - Finset.univ.sum fun i => fluxStar s (trace X u i) * jump (trace X v i)

private theorem cell_parts (a b : Real) (p q : Polynomial Real) :
    intervalIntegral (fun x => p.eval x * q.derivative.eval x) a b volume +
      intervalIntegral (fun x => q.eval x * p.derivative.eval x) a b volume =
        p.eval b * q.eval b - p.eval a * q.eval a := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := p.eval) (v := q.eval)
    (u' := p.derivative.eval) (v' := q.derivative.eval)
    (fun x _ => p.hasDerivAt x) (fun x _ => q.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable a b)
    (q.derivative.continuous.intervalIntegrable a b)
  rw [h]
  simp_rw [mul_comm (q.eval _) (p.derivative.eval _)]
  exact sub_add_cancel _ _

theorem periodic_parts (u v : Fin n -> Polynomial Real) :
    volumeTerm X u v + volumeTerm X v u =
      Finset.univ.sum fun i => jump (traceProduct (trace X u i) (trace X v i)) := by
  unfold volumeTerm
  rw [<- Finset.sum_add_distrib]
  simp_rw [cell_parts]
  simp only [jump, traceProduct, trace, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n)
    (fun i => (u i).eval (X.face i.val) * (v i).eval (X.face i.val))]

-- This holds without a degree restriction, in particular on every V_h^k.
theorem lemma5_3 (s : Alternating) (u v : Fin n -> Polynomial Real) :
    Dh X s u v = DhStar X s v u := by
  have h := periodic_parts X u v
  simp_rw [alternating_jump s, Finset.sum_add_distrib] at h
  unfold Dh DhStar
  linarith only [h]

-- Row i is the test function and column j the trial function.
def dgMatrix {Idx : Type*} (A : (Fin n -> Polynomial Real) -> (Fin n -> Polynomial Real) -> Real)
    (r : Idx -> Fin n -> Polynomial Real) : Matrix Idx Idx Real :=
  Matrix.of fun i j => A (r j) (r i)

theorem lemma5_3_matrix {Idx : Type*} (s : Alternating) (r : Idx -> Fin n -> Polynomial Real) :
    dgMatrix (Dh X s) r = (dgMatrix (DhStar X s) r).transpose := by
  ext i j
  exact lemma5_3 X s (r j) (r i)

end SBE.Section5.DG

namespace SBE.Section5.Field
open MeasureTheory Set SBE.Section3.Spatial

/-! ### Lemma 5.4. Deviation of the electric field from its cell average -/

variable {n : Nat} (X : Mesh n)

/-- We use the absolutely continuous representative of a one-dimensional
Sobolev function. Its a.e. derivative belongs to L-infinity. -/
structure W1Inf (E : Real -> Real) : Prop where
  ac : AbsolutelyContinuousOnInterval E (xL X) (xR X)
  bounded : MemLp (deriv E) Top.top (volume.restrict (Icc (xL X) (xR X)))

def cellMean (E : Real -> Real) (i : Fin n) : Real :=
  intervalIntegral E (X.face i.val) (X.face (i.val + 1)) volume / width X i

-- Integrate the distance on the two sides of x to obtain the factor 1/2.
private theorem integral_distance {a b x : Real} (hx : Membership.mem (Icc a b) x) :
    (intervalIntegral (fun y => abs (y - x)) a b volume) <= (b - a) ^ 2 / 2 := by
  have hc : Continuous (fun y : Real => abs (y - x)) := by fun_prop
  have hl := integral_pow_abs_sub_uIoc (a := x) (b := a) 1
  have hr := integral_pow_abs_sub_uIoc (a := x) (b := b) 1
  rw [uIoc_of_ge hx.1] at hl
  rw [uIoc_of_le hx.2] at hr
  norm_num [sq_abs] at hl hr
  rw [<- intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a x) (hc.intervalIntegrable x b),
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.2, hl, hr]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem field_deviation {E : Real -> Real} {a b : Real} (hab : a < b)
    (hac : AbsolutelyContinuousOnInterval E a b)
    (hd : MemLp (deriv E) Top.top (volume.restrict (Icc a b)))
    {x : Real} (hx : Membership.mem (Icc a b) x) :
    norm (E x - intervalIntegral E a b volume / (b - a)) <=
      (b - a) / 2 * lpNorm (deriv E) Top.top (volume.restrict (Icc a b)) := by
  let L := lpNorm (deriv E) Top.top (volume.restrict (Icc a b))
  have hL : 0 <= L := lpNorm_nonneg
  have hdiff (y : Real) (hy : Membership.mem (Icc a b) y) :
      norm (E x - E y) <= L * abs (y - x) := by
    have hsub := uIcc_subset_Icc hy hx
    have hac' := hac.mono (show Set.Subset (uIcc y x) (uIcc a b) by rwa [uIcc_of_le hab.le])
    rw [<- hac'.integral_deriv_eq_sub, abs_sub_comm y x]
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_le_lpNorm_exponent_top hd)] with z hz hz'
    exact hz (hsub (uIoc_subset_uIcc hz'))
  have hpos := sub_pos.mpr hab
  have heq : E x - intervalIntegral E a b volume / (b - a) =
      intervalIntegral (fun y => E x - E y) a b volume / (b - a) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hac.continuousOn.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  rw [heq, norm_div, Real.norm_of_nonneg hpos.le, div_le_iff_of_pos hpos]
  calc
    _ <= intervalIntegral (fun y => L * abs (y - x)) a b volume :=
      intervalIntegral.norm_integral_le_of_norm_le hab.le
        (.of_forall fun y hy => hdiff y (Ioc_subset_Icc_self hy))
        (Continuous.intervalIntegrable (by fun_prop) a b)
    _ = L * intervalIntegral (fun y => abs (y - x)) a b volume :=
      intervalIntegral.integral_const_mul _ _
    _ <= L * ((b - a) ^ 2 / 2) := mul_le_mul_of_nonneg_left (integral_distance hx) hL
    _ = _ := by unfold L; ring

theorem lemma5_4 {E : Real -> Real} (hE : W1Inf X E) (i : Fin n) :
    And (lpNorm (fun x => E x - cellMean X E i) Top.top (dx X i) <=
          width X i / 2 * lpNorm (deriv E) Top.top (dx X i))
        (width X i / 2 * lpNorm (deriv E) Top.top (dx X i) <=
          X.sigma * X.hx / 2 * lpNorm (deriv E) Top.top (dx X i)) := by
  have hw : 0 < width X i := X.hx_pos.trans_le (X.lower i)
  have hab := sub_pos.mp hw
  have hsub : Set.Subset (cell X i) (Icc (xL X) (xR X)) := Icc_subset_Icc
    (ordered_faces X (Nat.zero_le i.val) i.isLt.le) (ordered_faces X i.isLt le_rfl)
  have hac : AbsolutelyContinuousOnInterval E (X.face i.val) (X.face (i.val + 1)) :=
    hE.ac.mono (by
      rw [uIcc_of_le hab.le,
        uIcc_of_le (show xL X <= xR X from ordered_faces X (Nat.zero_le n) le_rfl)]
      exact hsub)
  have hd : MemLp (deriv E) Top.top (dx X i) :=
    hE.bounded.mono_measure (Measure.restrict_mono hsub le_rfl)
  constructor
  next =>
    have hc : ContinuousOn (fun x => E x - cellMean X E i) (cell X i) :=
      (hac.continuousOn.mono (by rw [uIcc_of_le hab.le]; exact Subset.rfl)).sub continuousOn_const
    have hmeas : AEStronglyMeasurable (fun x => E x - cellMean X E i) (dx X i) :=
      hc.aestronglyMeasurable measurableSet_Icc
    rw [<- toReal_eLpNorm, eLpNorm_exponent_top hmeas]
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) lpNorm_nonneg)
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [@ae_restrict_mem Real _ volume (cell X i) measurableSet_Icc] with x hx
    exact field_deviation hab hac hd hx
  next =>
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (X.upper i) (by norm_num)) lpNorm_nonneg

end SBE.Section5.Field

namespace SBE.Section5.Inverse
open MeasureTheory Polynomial

/-! ### Lemma 5.5. Inverse estimates on a single interval -/

-- Equip a finite-dimensional space with the norm of an injective realization.
-- Every linear operator on this space is bounded for that norm.
private theorem bound_by_injection {U Y Z : Type*} [AddCommGroup U] [Module Real U]
    [FiniteDimensional Real U] [NormedAddCommGroup Y] [NormedSpace Real Y]
    [NormedAddCommGroup Z] [NormedSpace Real Z]
    (f : LinearMap (RingHom.id Real) U Y) (hf : Function.Injective f)
    (g : LinearMap (RingHom.id Real) U Z) :
    Exists fun B : Real => And (0 < B) (forall u, norm (g u) <= B * norm (f u)) := by
  let := NormedAddCommGroup.induced U Y f hf
  let := NormedSpace.induced Real U Y f
  exact g.toContinuousLinearMap.bound

private abbrev refMeasure := volume.restrict (Set.Icc (0 : Real) 1)

private theorem refMem (p : Polynomial Real) :
    MemLp (fun x => p.eval x) 2 refMeasure := by
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
  exact ContinuousOn.integrableOn_compact isCompact_Icc (p.continuous.pow 2).continuousOn

private def refL2 :
    LinearMap (RingHom.id Real) (Polynomial Real) (Lp Real 2 refMeasure) where
  toFun p := (refMem p).toLp _
  map_add' p q := by
    rw [<- MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => eval_add
  map_smul' c p := by
    simp only [RingHom.id_apply, <- MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => eval_smul c p x

private theorem refL2_injective : Function.Injective refL2 := by
  intro p q h
  have he := (MemLp.toLp_eq_toLp_iff (refMem p) (refMem q)).mp h
  have he' := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one he
    p.continuous.continuousOn q.continuous.continuousOn
  exact p.eq_of_infinite_eval_eq q ((Set.Icc_infinite zero_lt_one).mono he')

private theorem refL2_sq (p : Polynomial Real) :
    norm (refL2 p) ^ 2 = intervalIntegral (fun x => p.eval x ^ 2) 0 1 volume := by
  rw [<- real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    <- integral_Icc_eq_integral_Ioc]
  simp only [Real.inner_apply, <- pow_two]
  exact integral_congr_ae ((refMem p).coeFn_toLp.pow_const 2)

private def refSup :
    LinearMap (RingHom.id Real) (Polynomial Real) C(Set.Icc (0 : Real) 1, Real) where
  toFun p := ContinuousMap.mk (fun x => p.eval x) (p.continuous.comp continuous_subtypeVal)
  map_add' p q := by ext x; exact eval_add
  map_smul' c p := by ext x; exact eval_smul c p x

-- Apply finite dimensionality twice, once to restriction into C([0,1])
-- and once to differentiation into L2([0,1]).
private theorem on_reference (k : Nat) :
    Exists fun C : Real => Exists fun D : Real => And (0 < C) <| And (0 < D) <|
      forall p : Polynomial Real, p.natDegree <= k ->
        And (intervalIntegral (fun x => p.derivative.eval x ^ 2) 0 1 volume <=
          D * intervalIntegral (fun x => p.eval x ^ 2) 0 1 volume)
        (forall x, Membership.mem (Set.Icc (0 : Real) 1) x ->
          p.eval x ^ 2 <= C * intervalIntegral (fun x => p.eval x ^ 2) 0 1 volume) := by
  let j := (degreeLT Real (k + 1)).subtype
  have hj : Function.Injective (refL2.comp j) :=
    refL2_injective.comp (Submodule.subtype_injective _)
  refine Exists.elim (bound_by_injection _ hj (refSup.comp j)) fun c hc => ?_
  refine Exists.elim (bound_by_injection _ hj (refL2.comp (derivative.comp j))) fun d hd => ?_
  refine Exists.intro (c ^ 2) <| Exists.intro (d ^ 2) <|
    And.intro (pow_pos hc.1 2) (And.intro (pow_pos hd.1 2) ?_)
  intro p hp
  have hp' : Membership.mem (degreeLT Real (k + 1)) p := by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, <- natDegree_le_iff_degree_le]
    exact hp
  let u : degreeLT Real (k + 1) := Subtype.mk p hp'
  rw [<- refL2_sq, <- refL2_sq]
  constructor
  next =>
    rw [<- mul_pow]
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (norm_nonneg _) (hd.2 u)
  next =>
    intro x hx
    have h : norm (p.eval x) <= c * norm (refL2 p) :=
      ((refSup p).norm_coe_le_norm (Subtype.mk x hx)).trans (hc.2 u)
    rw [<- mul_pow, <- sq_abs, <- Real.norm_eq_abs]
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (norm_nonneg _) h

private theorem rescale (p : Polynomial Real) (a b : Real) :
    (b - a) * (intervalIntegral (fun y => p.eval ((b - a) * y + a) ^ 2) 0 1 volume) =
      intervalIntegral (fun x => p.eval x ^ 2) a b volume := by
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
    intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun x => p.eval x ^ 2) (b - a) a

/-- Lemma 5.5. The constants are chosen before the interval and polynomial.
The pointwise estimate on the closed interval includes both endpoint traces. -/
theorem lemma5_5 (k : Nat) :
    Exists fun C : Real => Exists fun D : Real => And (0 < C) <| And (0 < D) <|
      forall (a b : Real), a < b -> forall p : Polynomial Real, p.natDegree <= k ->
        And ((b - a) ^ 2 * intervalIntegral (fun x => p.derivative.eval x ^ 2) a b volume <=
          D * intervalIntegral (fun x => p.eval x ^ 2) a b volume)
        (forall x, Membership.mem (Set.Icc a b) x ->
          (b - a) * p.eval x ^ 2 <= C * intervalIntegral (fun x => p.eval x ^ 2) a b volume) := by
  refine Exists.elim (on_reference k) fun c h => ?_
  refine Exists.elim h fun d bounds => ?_
  refine Exists.intro c <| Exists.intro d <| And.intro bounds.1 (And.intro bounds.2.1 ?_)
  intro a b hab p hp
  have hh := sub_pos.mpr hab
  let q := C (b - a) * X + C a
  have hq : q.natDegree <= 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ X).trans_eq natDegree_X) (by simp)
  have hpq : (p.comp q).natDegree <= k := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp hq).trans_eq (Nat.mul_one k)
  refine And.casesOn (bounds.2.2 (p.comp q) hpq) fun hder hsup => ?_
  have he (y : Real) : q.eval y = (b - a) * y + a := by simp [q]
  have hde (y : Real) : q.derivative.eval y = b - a := by simp [q]
  simp only [derivative_comp, eval_mul, eval_comp, he, hde, mul_pow] at hder
  rw [intervalIntegral.integral_const_mul] at hder
  constructor
  next =>
    rw [<- rescale p.derivative a b, <- rescale p a b, mul_left_comm, mul_left_comm d]
    exact mul_le_mul_of_nonneg_left hder hh.le
  next =>
    intro x hx
    have hy : Membership.mem (Set.Icc (0 : Real) 1) ((x - a) / (b - a)) :=
      And.intro (div_nonneg (sub_nonneg.mpr hx.1) hh.le)
        ((div_le_one hh).mpr (sub_le_sub hx.2 le_rfl))
    have hs := hsup _ hy
    simp only [eval_comp, he, mul_div_cancel_real _ hh.ne', sub_add_cancel] at hs
    rw [<- rescale p a b, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hs hh.le

end SBE.Section5.Inverse

namespace SBE.Section5.Inverse
open SBE.Section3.Spatial MeasureTheory

/-! ### Lemma 5.6. Local, global and periodic trace inequalities in V_h^k -/

section
variable {n : Nat} (X : Mesh n) (u : Fin n -> Polynomial Real)

def cellL2Sq (i : Fin n) : Real :=
  intervalIntegral (fun x => (u i).eval x ^ 2) (X.face i.val) (X.face (i.val + 1)) volume

def cellDerivSq (i : Fin n) : Real :=
  intervalIntegral (fun x => (u i).derivative.eval x ^ 2)
    (X.face i.val) (X.face (i.val + 1)) volume

-- Polynomial traces attain the supremum on the closed cell.
def cellSupSq (i : Fin n) : Real :=
  sSup ((fun x => (u i).eval x ^ 2) '' cell X i)

def globalL2Sq : Real := Finset.univ.sum fun i => cellL2Sq X u i
def globalDerivSq : Real := Finset.univ.sum fun i => cellDerivSq X u i
def globalSupSq : Real := sSup (Set.range (cellSupSq X u))
def jumpSq : Real := Finset.univ.sum fun i => jump (DG.trace X u i) ^ 2

theorem cellL2Sq_nonneg (i : Fin n) : 0 <= cellL2Sq X u i :=
  intervalIntegral.integral_nonneg (sub_pos.mp (X.hx_pos.trans_le (X.lower i))).le
    (fun _ _ => sq_nonneg _)

-- Each cell contributes two traces, once as the left and once as the right
-- member of a pair, including the periodic interface. This gives the factor 4.
private theorem jump_bound (A : Real)
    (hu : forall i x, Membership.mem (cell X i) x -> (u i).eval x ^ 2 <= A * cellL2Sq X u i) :
    jumpSq X u <= 4 * A * globalL2Sq X u := by
  have he (i : Fin n) : X.face i.val <= X.face (i.val + 1) :=
    (sub_pos.mp (X.hx_pos.trans_le (X.lower i))).le
  calc
    jumpSq X u <= Finset.univ.sum fun i => (2 * A * cellL2Sq X u i +
        2 * A * cellL2Sq X u (finRotate n i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hm := hu i _ (Set.right_mem_Icc.mpr (he i))
      have hp := hu (finRotate n i) _ (Set.left_mem_Icc.mpr (he (finRotate n i)))
      have hs := sq_nonneg ((DG.trace X u i).minus + (DG.trace X u i).plus)
      unfold jump
      simp only [DG.trace] at hs
      simp only [DG.trace]
      nlinarith only [hm, hp, hs]
    _ = 4 * A * globalL2Sq X u := by
      rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum,
        Equiv.sum_comp (finRotate n) (cellL2Sq X u)]
      unfold globalL2Sq
      ring

end

/-- Lemma 5.6. Both constants from Lemma 5.5 work simultaneously for all
meshes, all cells and all piecewise polynomials of degree at most k. -/
theorem lemma5_6 (k : Nat) :
    Exists fun C : Real => Exists fun D : Real => And (0 < C) <| And (0 < D) <|
      forall {n : Nat} (X : Mesh n) (u : Fin n -> Polynomial Real),
      (forall i, (u i).natDegree <= k) ->
      And (forall i, And (cellSupSq X u i <= C / width X i * cellL2Sq X u i)
        (cellDerivSq X u i <= D / width X i ^ 2 * cellL2Sq X u i))
      (And (globalSupSq X u <= C / X.hx * globalL2Sq X u)
        (And (globalDerivSq X u <= D / X.hx ^ 2 * globalL2Sq X u)
          (jumpSq X u <= 4 * C / X.hx * globalL2Sq X u))) := by
  refine Exists.elim (lemma5_5 k) fun C h => ?_
  refine Exists.elim h fun D bounds => ?_
  have hC := bounds.1
  have hD := bounds.2.1
  have H := bounds.2.2
  refine Exists.intro C <| Exists.intro D <| And.intro hC (And.intro hD ?_)
  intro n X u hu
  have hw (i : Fin n) : 0 < width X i := X.hx_pos.trans_le (X.lower i)
  have he (i : Fin n) : X.face i.val < X.face (i.val + 1) := sub_pos.mp (hw i)
  have hcell (i : Fin n) := H _ _ (he i) (u i) (hu i)
  have hpt (i : Fin n) (x : Real) (hx : Membership.mem (cell X i) x) :
      (u i).eval x ^ 2 <= C / width X i * cellL2Sq X u i := by
    rw [div_mul_eq_mul_div, le_div_iff_of_pos (hw i), mul_comm _ (width X i)]
    exact (hcell i).2 x hx
  have hloc (i : Fin n) :
      And (cellSupSq X u i <= C / width X i * cellL2Sq X u i)
        (cellDerivSq X u i <= D / width X i ^ 2 * cellL2Sq X u i) := by
    constructor
    next =>
      apply csSup_le ((Set.nonempty_Icc.mpr (he i).le).image _)
      intro y hy
      refine Exists.elim hy fun x hx => ?_
      rw [<- hx.2]
      exact hpt i x hx.1
    next =>
      rw [div_mul_eq_mul_div, le_div_iff_of_pos (pow_pos (hw i) 2),
        mul_comm _ (width X i ^ 2)]
      exact (hcell i).1
  have hscale (i : Fin n) : C / width X i * cellL2Sq X u i <=
      C / X.hx * cellL2Sq X u i :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le X.hx_pos (X.lower i))
      (cellL2Sq_nonneg X u i)
  refine And.intro hloc (And.intro ?_ (And.intro ?_ ?_))
  next =>
    have : Nonempty (Fin n) := Nonempty.intro (Fin.mk 0 X.positive)
    apply csSup_le (Set.range_nonempty _)
    intro y hy
    refine Exists.elim hy fun i hi => ?_
    rw [<- hi]
    apply ((hloc i).1.trans (hscale i)).trans
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => cellL2Sq_nonneg X u j) (Finset.mem_univ i))
      (div_nonneg hC.le X.hx_pos.le)
  next =>
    unfold globalDerivSq globalL2Sq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hw_sq : X.hx ^ 2 <= width X i ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self X.hx_pos.le (X.lower i)
    exact (hloc i).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hD.le (pow_pos X.hx_pos 2) hw_sq) (cellL2Sq_nonneg X u i))
  next =>
    rw [mul_div_assoc]
    exact jump_bound X u _ (fun i x hx => (hpt i x hx).trans (hscale i))

end SBE.Section5.Inverse

namespace SBE.Section5

/-- Young's inequality in the normalization used at the end of Section 5.1. -/
theorem young (a b : Real) {alpha : Real} (h_alpha : 0 < alpha) :
    a * b <= alpha * a ^ 2 + b ^ 2 / (4 * alpha) := by
  field_simp
  nlinarith [sq_nonneg (2 * alpha * a - b)]

/-- Finite Abel transformation, with the two exterior terms retained. -/
theorem abel (u F : Nat -> Real) (n : Nat) :
    ((Finset.range n).sum fun j => u j * (F (j + 1) - F j)) =
      u n * F n - u 0 * F 0 -
        (Finset.range n).sum fun j => (u (j + 1) - u j) * F (j + 1) := by
  rw [eq_sub_iff_add_eq, <- Finset.sum_add_distrib,
    <- Finset.sum_range_sub (fun j => u j * F j)]
  exact Finset.sum_congr rfl fun j _ => by ring

end SBE.Section5

namespace SBE.Section5.ContinuousEnergy
open SBE.Section3.Spatial SBE.Section3.Kinetic MeasureTheory

/-! ### Continuous energies motivating the discrete estimates, (5.3)-(5.7)

The two balance laws are predicates on regular solutions. The time variable
comes first. Spatial derivatives refer to the chosen representatives.
-/

variable {n : Nat} (X : Mesh n)

abbrev space : Measure Real := volume.restrict (Set.Icc (xL X) (xR X))
def phase : Measure (Prod Real Real) := (space X).prod volume

def densitySq (rho : Real -> Real -> Real) (t : Real) : Real :=
  integral (space X) (fun x => rho t x ^ 2)

def fieldSup (E : Real -> Real) : Real :=
  (eLpNorm E Top.top (space X)).toReal

-- (5.4) The weighted L2 condition prevents use of the fallback integral
-- value for a nonintegrable function.
def inMicroL2 (theta : Real) (g : Real -> Real -> Real) : Prop :=
  MemLp (fun z : Prod Real Real => g z.1 z.2 / Real.sqrt (maxwell theta z.2)) 2 (phase X)

def microSq (theta : Real) (g : Real -> Real -> Real) : Real :=
  integral (phase X) (fun z => g z.1 z.2 ^ 2 / maxwell theta z.2)

def kineticEnergy (theta eps : Real) (rho : Real -> Real -> Real)
    (g : Real -> Real -> Real -> Real) (t : Real) : Real :=
  densitySq X rho t + eps ^ 2 * microSq X theta (g t)

-- (5.3) Kinetic energy balance at time t.
def kineticIdentity (theta eps sigma_s : Real) (rho : Real -> Real -> Real)
    (g : Real -> Real -> Real -> Real)
    (E : Real -> Real) (t : Real) : Prop :=
  let work := fun z : Prod Real Real => E z.1 * z.2 * g t z.1 z.2 ^ 2 / maxwell theta z.2
  let coupling := fun z : Prod Real Real => E z.1 * z.2 * rho t z.1 * g t z.1 z.2
  And (0 < theta) <| And (MemLp (rho t) 2 (space X)) <| And (inMicroL2 X theta (g t)) <|
  And (Integrable work (phase X)) <| And (Integrable coupling (phase X)) <|
  Exists fun d => And (HasDerivAt (kineticEnergy X theta eps rho g) d t)
    (d / 2 + eps / (2 * theta) * integral (phase X) work +
      1 / theta * integral (phase X) coupling + sigma_s * microSq X theta (g t) = 0)

-- (5.6) Drift-diffusion energy balance at time t.
def macroIdentity (theta sigma_s D : Real) (rho : Real -> Real -> Real)
    (E : Real -> Real) (t : Real) : Prop :=
  And (MemLp (rho t) 2 (space X)) <| And (MemLp (deriv (rho t)) 2 (space X)) <|
  And (Integrable (fun x => deriv E x * rho t x ^ 2) (space X)) <|
  Exists fun d => And (HasDerivAt (densitySq X rho) d t)
    (d / 2 + D * integral (space X) (fun x => deriv (rho t) x ^ 2) / sigma_s =
      D / (2 * sigma_s * theta) * integral (space X) (fun x => deriv E x * rho t x ^ 2))

private theorem gronwall {f : Real -> Real} {K t : Real} (ht : 0 <= t)
    (hc : ContinuousOn f (Set.Icc 0 t))
    (h : forall s, Membership.mem (Set.Ico 0 t) s ->
      Exists fun d => And (HasDerivAt f d s) (d <= K * f s)) :
    f t <= Real.exp (K * t) * f 0 := by
  have hd (s) (hs : Membership.mem (Set.Ico 0 t) s) :
      And (HasDerivWithinAt f (deriv f s) (Set.Ici s) s) (deriv f s <= K * f s) := by
    refine Exists.elim (h s hs) fun d hd => ?_
    rw [hd.1.deriv]
    exact And.intro hd.1.hasDerivWithinAt hd.2
  have hle := @le_gronwallBound_of_liminf_deriv_right_le f (deriv f) (f 0) K 0 0 t hc
    (fun s hs _ hr => (hd s hs).1.liminf_right_slope_le hr) le_rfl
    (fun s hs => by simpa using (hd s hs).2) t (And.intro ht le_rfl)
  have hb : gronwallBound (f 0) K 0 t = f 0 * Real.exp (K * t) := by
    by_cases hz : K = 0 <;> simp [gronwallBound, hz]
  rwa [sub_zero, hb, mul_comm] at hle

private theorem field_bound (E : Real -> Real) (hE : MemLp E Top.top (space X)) :
    Filter.Eventually (fun x => abs (E x) <= fieldSup X E) (ae (space X)) := by
  simpa only [Real.norm_eq_abs, fieldSup, toReal_eLpNorm] using ae_le_lpNorm_exponent_top hE

-- Young's inequality for the field coupling, followed by the exact Gaussian
-- second moment from Section 3. No velocity cutoff is needed for this estimate.
private theorem pointwise_coupling {theta sigma_s M B E v r g : Real}
    (h_theta : 0 < theta) (h_sigma_s : 0 < sigma_s)
    (hm : 0 < M) (he : abs E <= B) :
    -(1 / theta) * (E * v * r * g) <=
      sigma_s * (g ^ 2 / M) + B ^ 2 / (4 * theta ^ 2 * sigma_s) * (r ^ 2 * (v ^ 2 * M)) := by
  have he2 := sq_le_sq.mpr (he.trans (le_abs_self B))
  have hs := mul_le_mul_of_nonneg_right he2 (sq_nonneg (v * r * M))
  field_simp
  nlinarith only [hs, sq_nonneg (2 * theta * sigma_s * g + E * v * r * M)]

theorem coupling_bound {theta sigma_s : Real} {E : Real -> Real}
    {rho g : Real -> Real -> Real} {s : Real}
    (h_theta : 0 < theta) (h_sigma_s : 0 < sigma_s) (hE : MemLp E Top.top (space X))
    (hr : MemLp (rho s) 2 (space X)) (hg : inMicroL2 X theta g)
    (hi : Integrable (fun z : Prod Real Real => E z.1 * z.2 * rho s z.1 * g z.1 z.2) (phase X)) :
    -(1 / theta) * (integral (phase X) (fun z => E z.1 * z.2 * rho s z.1 * g z.1 z.2)) <=
      sigma_s * microSq X theta g +
        fieldSup X E ^ 2 / (4 * theta * sigma_s) * densitySq X rho s := by
  have h2 : integral volume (fun v => v ^ 2 * maxwell theta v) = theta := continuous_second h_theta
  have hv := Integrable.of_integral_ne_zero (h2.trans_ne h_theta.ne')
  have hw : Integrable (fun z : Prod Real Real => g z.1 z.2 ^ 2 / maxwell theta z.2) (phase X) := by
    refine (MemLp.integrable_sq hg).congr (.of_forall fun z => ?_)
    simp only [div_pow, Real.sq_sqrt (maxwell_pos h_theta z.2).le]
  have hae :
      Filter.Eventually (fun z : Prod Real Real => abs (E z.1) <= fieldSup X E) (ae (phase X)) :=
    Measure.quasiMeasurePreserving_fst.ae (field_bound X E hE)
  have hc := (hr.integrable_sq.mul_prod hv).const_mul (fieldSup X E ^ 2 / (4 * theta ^ 2 * sigma_s))
  have h := integral_mono_ae (hi.const_mul (-(1 / theta))) ((hw.const_mul sigma_s).add hc)
    (hae.mono fun z hz => pointwise_coupling h_theta h_sigma_s (maxwell_pos h_theta z.2) hz)
  simp only [Pi.add_apply] at h
  rw [integral_add (hw.const_mul sigma_s) hc, integral_const_mul, integral_const_mul,
    integral_const_mul, phase,
    integral_prod_mul (fun x => rho s x ^ 2) (fun v => v ^ 2 * maxwell theta v), h2] at h
  refine h.trans_eq ?_
  unfold microSq densitySq phase
  congr 1
  field_simp

-- (5.5) Specialize the balance to eps = 0 and use the integrated Young estimate.
theorem eq5_5 (rho : Real -> Real -> Real)
    (g : Real -> Real -> Real -> Real) (E : Real -> Real) {theta sigma_s t : Real}
    (ht : 0 <= t) (hc : ContinuousOn (densitySq X rho) (Set.Icc 0 t))
    (h : forall s, Membership.mem (Set.Ico 0 t) s -> kineticIdentity X theta 0 sigma_s rho g E s)
    (h_sigma_s : 0 < sigma_s) (hE : MemLp E Top.top (space X)) :
    densitySq X rho t <=
      Real.exp (1 / (2 * theta) * fieldSup X E ^ 2 * t / sigma_s) * densitySq X rho 0 := by
  rw [<- div_mul_eq_mul_div]
  apply gronwall ht hc
  intro s hs
  refine And.casesOn (h s hs) fun h_theta regular => ?_
  refine And.casesOn regular fun hr rest => ?_
  refine And.casesOn rest fun hg work => ?_
  have hYoung := coupling_bound X h_theta h_sigma_s hE hr hg work.2.1
  refine Exists.elim work.2.2 fun d balance => ?_
  refine And.casesOn balance fun hd heq => ?_
  have he : kineticEnergy X theta 0 rho g = densitySq X rho := by
    funext u
    simp [kineticEnergy]
  rw [he] at hd
  refine Exists.intro d (And.intro hd ?_)
  simp only [zero_div, zero_mul, add_zero] at heq
  calc
    d <= 2 * (fieldSup X E ^ 2 / (4 * theta * sigma_s) * densitySq X rho s) := by
      linarith only [heq, hYoung]
    _ = _ := by ring

-- (5.7) The growth constant here is D / theta. For E_x = 0 the bound is dissipative.
theorem eq5_7 (rho : Real -> Real -> Real) (E : Real -> Real) {theta sigma_s D t : Real}
    (h_theta : 0 < theta) (h_sigma_s : 0 < sigma_s) (hD : 0 <= D) (ht : 0 <= t)
    (hE : MemLp (deriv E) Top.top (space X)) (hc : ContinuousOn (densitySq X rho) (Set.Icc 0 t))
    (h : forall s, Membership.mem (Set.Ico 0 t) s -> macroIdentity X theta sigma_s D rho E s) :
    densitySq X rho t <=
      Real.exp (D / theta * fieldSup X (deriv E) * t / sigma_s) * densitySq X rho 0 := by
  rw [<- div_mul_eq_mul_div]
  apply gronwall ht hc
  intro s hs
  refine And.casesOn (h s hs) fun hr rest => ?_
  refine And.casesOn rest.2 fun hi balance => ?_
  refine Exists.elim balance fun d hd_eq => ?_
  refine And.casesOn hd_eq fun hd heq => ?_
  refine Exists.intro d (And.intro hd ?_)
  have hle : (integral (space X) (fun x => deriv E x * rho s x ^ 2)) <=
      fieldSup X (deriv E) * densitySq X rho s := by
    unfold densitySq
    rw [<- integral_const_mul]
    apply integral_mono_ae hi (hr.integrable_sq.const_mul _)
    filter_upwards [field_bound X _ hE] with x hx
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _)
  have hg : 0 <= integral (space X) (fun x => deriv (rho s) x ^ 2) :=
    integral_nonneg fun x => sq_nonneg _
  have hb := mul_le_mul_of_nonneg_left hle (show 0 <= D / (2 * sigma_s * theta) by positivity)
  have hpos := div_nonneg (mul_nonneg hD hg) h_sigma_s.le
  calc
    d <= 2 * (D / (2 * sigma_s * theta) * (fieldSup X (deriv E) * densitySq X rho s)) := by
      linarith only [heq, hb, hpos]
    _ = _ := by ring

end SBE.Section5.ContinuousEnergy

namespace SBE.Section5.Micro
open SBE.Section3.Velocity SBE.Section3.Discrete

/-! ### Lemma 5.7. Preservation of microscopic orthogonality

The test space can be any real inner product space, in particular Vh X k.
The proof uses the weak equation (4.1b) for every test function. It does not
require a particular spatial upwind operator or order of velocity reconstruction.
-/

variable {nv : Nat} (V : Grid nv) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Real H]

/-- Mean in the spatial test space. In contrast to a scalar test, this is a function of x. -/
def meanH (g : Fin nv -> H) : H :=
  Finset.univ.sum fun j => HSMul.hSMul (weight V j) (g j)

/-- Velocity inner product of an H-valued field and a scalar velocity profile. -/
def pairH (M : Values nv) (g : Fin nv -> H) (f : Values nv) : H :=
  Finset.univ.sum fun j => HSMul.hSMul (weight V j * (f j / M j)) (g j)

theorem pairH_maxwell {M : Values nv} (hM : forall j, 0 < M j) (g : Fin nv -> H) :
    pairH V M g M = meanH V g := by
  unfold pairH meanH
  exact Finset.sum_congr rfl fun j _ => by rw [div_self (hM j).ne', mul_one]

/-- Orthogonality to every element of span{M}, with the same weighted inner product. -/
theorem pairH_span {M f : Values nv} (hM : forall j, 0 < M j)
    {g : Fin nv -> H} (hg : meanH V g = 0)
    (hf : Membership.mem (Submodule.span Real ({M} : Set (Values nv))) f) : pairH V M g f = 0 := by
  refine Exists.elim (Submodule.mem_span_singleton.mp hf) fun c hc => ?_
  subst f
  calc
    pairH V M g (HSMul.hSMul c M) = HSMul.hSMul c (meanH V g) := by
      unfold pairH meanH
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self (hM j).ne', mul_one,
        smul_smul, mul_comm]
    _ = 0 := by rw [hg, smul_zero]

theorem test_mean (g : Fin nv -> H) (psi : H) :
    mean V (fun j => inner Real (g j) psi) = inner Real (meanH V g) psi := by
  simp only [mean, meanH, sum_inner, real_inner_smul_left]

/-- F is the face flux already tested against psi, including the factor -E.
Index 0 is the left boundary and index nv the right boundary. -/
def acceleration (F : Fin (nv + 1) -> Real) : Values nv :=
  fun j => (F j.succ - F j.castSucc) / hv V

theorem acceleration_mean (F : Fin (nv + 1) -> Real) :
    mean V (acceleration V F) = F (Fin.last nv) - F 0 := by
  have hh := (hv_pos V).ne'
  simp only [mean, weight, acceleration, mul_div_cancel_real _ hh, Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]

/-- Equation (5.9). The projection removes exactly the weighted mean of transport. -/
theorem transport_mean {M : Values nv} (hm : Assumption3_2 V M) (d : Values nv) :
    mean V (fun j => d j - projH V M d j) = 0 :=
  remainder_zero V hm d

/-- Both the DG density term and the electric drift have this velocity dependence. -/
theorem drift_mean {M : Values nv} (hm : Assumption3_2 V M) (c : Real) :
    mean V (fun j => c * (node V j * M j)) = 0 := by
  rw [mean_scale]
  have h := hm.mu1
  simp only [moment, pow_one] at h
  rw [h, mul_zero]

/-- Scalar forms evaluated at a time step. No assumption of cancellation is made
on the interior fluxes, the upwind form or the two density forms. -/
structure Forms (nv : Nat) (H : Type*) where
  upwind : H -> Values nv
  forceFlux : H -> Fin (nv + 1) -> Real
  adjoint : H -> Real
  field : H -> Real

def ZeroBoundaryFlux (A : Forms nv H) : Prop :=
  forall psi, And (A.forceFlux psi 0 = 0) (A.forceFlux psi (Fin.last nv) = 0)

/-- Equation (4.1b) multiplied by dt, with the collision term on the left.
A.adjoint psi = D_h^*(rho_next,psi), A.field psi = (E_next * rho_next,psi).
The old upwind transport and acceleration have the same negative sign on the right. -/
def WeakStep (M : Values nv) (eps sigma_s dt theta : Real) (A : Forms nv H)
    (g g' : Fin nv -> H) : Prop :=
  forall (psi : H) (j : Fin nv),
    (eps ^ 2 + sigma_s * dt) * inner Real (g' j) psi =
      eps ^ 2 * inner Real (g j) psi -
        eps * dt * (A.upwind psi j - projH V M (A.upwind psi) j) -
        eps * dt * acceleration V (A.forceFlux psi) j -
        (dt * (A.field psi / theta - A.adjoint psi)) * (node V j * M j)

variable {M : Values nv} {eps sigma_s dt theta : Real}

/-- The exact averaged weak equation, before division. -/
theorem mean_step {A : Forms nv H} {g g' : Fin nv -> H}
    (hm : Assumption3_2 V M) (hb : ZeroBoundaryFlux A)
    (step : WeakStep V M eps sigma_s dt theta A g g') (psi : H) :
    (eps ^ 2 + sigma_s * dt) * inner Real (meanH V g') psi =
      eps ^ 2 * inner Real (meanH V g) psi := by
  have h := congrArg (mean V) (funext (step psi))
  rw [mean_scale, mean_sub, mean_sub, mean_sub, mean_scale, mean_scale, mean_scale,
    transport_mean V hm, acceleration_mean, (hb psi).1, (hb psi).2, drift_mean V hm,
    test_mean, test_mean] at h
  simpa only [sub_self, mul_zero, sub_zero] using h

/-- The scalar factor in the induction argument of Lemma 5.7. -/
theorem mean_step_ratio {A : Forms nv H} {g g' : Fin nv -> H}
    (hm : Assumption3_2 V M) (hb : ZeroBoundaryFlux A)
    (hden : Ne (eps ^ 2 + sigma_s * dt) 0) (step : WeakStep V M eps sigma_s dt theta A g g') :
    meanH V g' = HSMul.hSMul (eps ^ 2 / (eps ^ 2 + sigma_s * dt)) (meanH V g) := by
  apply ext_inner_right Real
  intro psi
  rw [real_inner_smul_left, div_mul_eq_mul_div, eq_div_iff hden, mul_comm]
  exact mean_step V hm hb step psi

/-- Equation (5.8). The nondegeneracy condition also allows eps = 0 with sigma_s dt > 0. -/
theorem lemma5_7 (hm : Assumption3_2 V M) (hM : forall j, 0 < M j)
    (hden : Ne (eps ^ 2 + sigma_s * dt) 0) (A : Nat -> Forms nv H) (g : Nat -> Fin nv -> H)
    (h_0 : meanH V (g 0) = 0) (hb : forall n, ZeroBoundaryFlux (A n))
    (step : forall n, WeakStep V M eps sigma_s dt theta (A n) (g n) (g (n + 1))) (n : Nat) :
    And (meanH V (g n) = 0) (pairH V M (g n) M = 0) := by
  rw [pairH_maxwell V hM, and_self]
  induction n with
  | zero => exact h_0
  | succ n ih =>
    rw [mean_step_ratio V hm (hb n) hden (step n), ih, smul_zero]

/-- Specialization to the normalized Maxwellian of Section 3 on the DG test space. -/
theorem lemma5_7_modified {nx : Nat} {X : SBE.Section3.Spatial.Mesh nx} {k : Nat}
    (h_theta : 0 < theta) (hden : Ne (eps ^ 2 + sigma_s * dt) 0)
    (A : Nat -> Forms nv (Vh X k)) (g : Nat -> Fin nv -> Vh X k)
    (h_0 : meanH V (g 0) = 0) (hb : forall n, ZeroBoundaryFlux (A n))
    (step : forall n, WeakStep V (modified V theta) eps sigma_s dt theta (A n) (g n) (g (n + 1)))
    (n : Nat) :
    And (meanH V (g n) = 0) (pairH V (modified V theta) (g n) (modified V theta) = 0) :=
  lemma5_7 V (assumption3_2 V h_theta) (modified_pos V h_theta) hden A g h_0 hb step n

end SBE.Section5.Micro

namespace SBE.Section5.Parameters

/-! ### Table 2. Notation introduced before Proposition 5.8

These are the rational expressions themselves. Their denominators and regimes
of use belong to the subsequent stability proposition. -/

variable (mu eps sigma_s theta vmax B Cinv C1 hx hv : Real)

def lambdaX := (1 - mu) / (12 * Cinv * vmax)
def lambdaV := (1 - mu) / 6
def lambda1B := mu * sigma_s * theta / (3 * vmax)
def lambda2B := (1 - mu) * sigma_s * theta / (12 * vmax)
def lambdaB := sigma_s * theta / (15 * vmax)

def tauX := 2 * eps ^ 2 * hx / (12 * eps * vmax * Cinv - (1 - mu) * sigma_s * hx)
def tau1V := 2 * eps ^ 2 * hv / (6 * eps * B - (1 - mu) * sigma_s * hv)
def tau2V := 2 * eps ^ 2 * theta * hv /
  (3 * eps * theta * B + (6 * eps * B * vmax - (1 - mu) * sigma_s * theta) * hv)

-- theta * sqrt(theta) is theta^(3/2) for the positive temperatures considered here.
def K1 := 3 * Real.sqrt C1 * vmax * B ^ 2 / (2 * theta * Real.sqrt theta * mu * sigma_s)
def K2 := max (Real.sqrt C1 * B / (2 * eps * Real.sqrt theta))
  ((6 * eps * B * vmax - 2 * mu * sigma_s * theta) / (eps ^ 2 * theta))

end SBE.Section5.Parameters

end
