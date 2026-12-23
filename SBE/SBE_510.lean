import SBE.SBE_5_lemma

/-!
# Proposition 5.10. Stability in the diffusion limit

Step encodes (5.39a,b) at eps = 0. No velocity
difference survives at this order. The degree k and the choice of alternating
flux are arbitrary. As in Section 5 the spatial boundary is periodic.

The proof constructs the elementwise projection of E * rho. Testing the
microscopic equation by g_j and by that projection completes a square and
eliminates the auxiliary discrete gradient from the energy argument.
-/

noncomputable section
set_option autoImplicit false

namespace SBE.Section5.P510
open MeasureTheory SBE.Section3 SBE.Section3.Spatial SBE.Section3.Velocity
open SBE.Section3.Discrete SBE.Section5.Inverse
open Set

abbrev Poly := Polynomial Real
abbrev Space (n : Nat) := Fin n -> Poly
def Degree {n : Nat} (k : Nat) (u : Space n) : Prop := forall i, (u i).natDegree <= k

variable {n nv k : Nat} (X : Mesh n) (V : Grid nv)

def pair (u v : Space n) : Real :=
  Finset.univ.sum fun i =>
    intervalIntegral (fun x => (u i).eval x * (v i).eval x)
      (X.face i.val) (X.face (i.val + 1)) volume

def fieldPair (E : Real -> Real) (u v : Space n) : Real :=
  Finset.univ.sum fun i =>
    intervalIntegral (fun x => E x * (u i).eval x * (v i).eval x)
      (X.face i.val) (X.face (i.val + 1)) volume

def fieldNorm (E : Real -> Real) : Real := lpNorm E Top.top (ContinuousEnergy.space X)

private theorem faces (i : Fin n) : X.face i.val < X.face (i.val + 1) :=
  sub_pos.mp (X.hx_pos.trans_le (X.lower i))

private theorem inside (i : Fin n) : Set.Subset (cell X i) (Icc (xL X) (xR X)) :=
  Icc_subset_Icc (ordered_faces X (Nat.zero_le i.val) i.isLt.le)
    (ordered_faces X i.isLt le_rfl)

private theorem ac_cell {E : Real -> Real} (h : Field.W1Inf X E) (i : Fin n) :
    AbsolutelyContinuousOnInterval E (X.face i.val) (X.face (i.val + 1)) :=
  h.ac.mono (by
    rw [uIcc_of_le (faces X i).le,
      uIcc_of_le (show xL X <= xR X from ordered_faces X (Nat.zero_le n) le_rfl)]
    exact inside X i)

private theorem field_bound {E : Real -> Real} (h : Field.W1Inf X E) (i : Fin n)
    {x : Real} (hx : Membership.mem (cell X i) x) : abs (E x) <= fieldNorm X E := by
  have hab : xL X < xR X := by
    exact lt_of_le_of_lt (ordered_faces X (Nat.zero_le i.val) i.isLt.le)
      ((faces X i).trans_le (ordered_faces X i.isLt le_rfl))
  have hc := h.ac.continuousOn
  rw [uIcc_of_le hab.le] at hc
  have hm : MemLp E Top.top (ContinuousEnergy.space X) := by
    have : IsFiniteMeasure (ContinuousEnergy.space X) := by
      unfold ContinuousEnergy.space
      infer_instance
    refine Exists.elim (isCompact_Icc.exists_bound_of_continuousOn hc) fun B hb => ?_
    apply MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) B
    filter_upwards [@ae_restrict_mem Real _ volume (Icc (xL X) (xR X)) measurableSet_Icc]
      with y hy
    exact hb y hy
  have he : EqOn (fun y => max (abs (E y)) (fieldNorm X E))
      (fun _ => fieldNorm X E) (Icc (xL X) (xR X)) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne _ (hc.abs.sup continuousOn_const)
      continuousOn_const
    filter_upwards [ae_le_lpNorm_exponent_top hm] with y hy
    exact max_eq_right (by simpa only [Real.norm_eq_abs, fieldNorm] using hy)
  exact (le_max_left _ _).trans_eq (he (inside X i hx))

private theorem deriv_mem {E : Real -> Real} (h : Field.W1Inf X E) (i : Fin n) :
    MemLp (deriv E) Top.top (dx X i) :=
  h.bounded.mono_measure (Measure.restrict_mono (inside X i) le_rfl)

private theorem deviation {E : Real -> Real} (h : Field.W1Inf X E) (i : Fin n)
    {x : Real} (hx : Membership.mem (cell X i) x) :
    abs (E x - Field.cellMean X E i) <= width X i / 2 * fieldNorm X (deriv E) := by
  have hp := Field.field_deviation (faces X i) (ac_cell X h i) (deriv_mem X h i) hx
  rw [Real.norm_eq_abs] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (half_pos (sub_pos.mpr (faces X i))).le
  unfold fieldNorm
  rw [<- toReal_eLpNorm, <- toReal_eLpNorm]
  exact ENNReal.toReal_mono h.bounded.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (inside X i) le_rfl))

/-! ### The polynomial representative of the cellwise L2 projection -/

section Projection
open Polynomial

private theorem polyMem (i : Fin n) (p : Poly) :
    MemLp (fun x => p.eval x) 2 (dx X i) := by
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
  exact ContinuousOn.integrableOn_compact isCompact_Icc (p.continuous.pow 2).continuousOn

private def embed (i : Fin n) : LinearMap (RingHom.id Real) Poly (CellL2 X i) where
  toFun p := (polyMem X i p).toLp _
  map_add' p q := by
    rw [<- MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => eval_add
  map_smul' c p := by
    simp only [RingHom.id_apply, <- MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => eval_smul c p x

private theorem pair_repr (i : Fin n) {f : Real -> Real} (hf : MemLp f 2 (dx X i))
    (p : Poly) :
    inner Real (hf.toLp f) (embed X i p) =
      intervalIntegral (fun x => f x * p.eval x) (X.face i.val) (X.face (i.val + 1)) volume := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (faces X i).le,
    <- integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (polyMem X i p).coeFn_toLp] with x hx hy
  change inner Real (hf.toLp f x) ((polyMem X i p).toLp _ x) = _
  rw [hx, hy, Real.inner_apply, mul_comm]

private theorem degree_mem {p : Poly} :
    Iff (Membership.mem (degreeLT Real (k + 1)) p) (p.natDegree <= k) := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, <- natDegree_le_iff_degree_le]

private def Projects (k : Nat) (E : Real -> Real) (u : Space n) (i : Fin n) (p : Poly) :=
  And (p.natDegree <= k) (forall w : Poly, w.natDegree <= k ->
    intervalIntegral (fun x => p.eval x * w.eval x) (X.face i.val) (X.face (i.val + 1)) volume =
    intervalIntegral (fun x => E x * (u i).eval x * w.eval x)
      (X.face i.val) (X.face (i.val + 1)) volume)

private theorem project_cell {E : Real -> Real} (h : Field.W1Inf X E) (u : Space n)
    (i : Fin n) (k : Nat) : Exists fun p => Projects X k E u i p := by
  let f := fun x => E x * (u i).eval x
  have hc := (ac_cell X h i).continuousOn
  rw [uIcc_of_le (faces X i).le] at hc
  have hf : MemLp f 2 (dx X i) := by
    have hc' : ContinuousOn f (cell X i) := hc.mul (u i).continuous.continuousOn
    apply (memLp_two_iff_integrable_sq (hc'.aestronglyMeasurable measurableSet_Icc)).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (hc'.pow 2)
  let A := (embed X i).comp (degreeLT Real (k + 1)).subtype
  let W := LinearMap.range A
  have : FiniteDimensional Real W := LinearMap.finiteDimensional_range A
  let v := hf.toLp _
  refine Exists.elim (W.starProjection_apply_mem v) fun p hp => ?_
  refine Exists.intro p.val (And.intro (degree_mem.mp p.property) ?_)
  intro w hw
  have hw' : Membership.mem W (embed X i w) :=
    Exists.intro (Subtype.mk w (degree_mem.mpr hw)) rfl
  have ho := Submodule.starProjection_inner_eq_zero (K := W) v _ hw'
  rw [inner_sub_left, sub_eq_zero, <- hp] at ho
  exact (pair_repr X i (polyMem X i p.val) w).symm.trans
    (ho.symm.trans (pair_repr X i hf w))

end Projection


/-! ### Inverse estimates and the projected field at cell endpoints -/

def Cinv (k : Nat) : Real := Classical.choose (lemma5_6 k)

theorem Cinv_pos (k : Nat) : 0 < Cinv k :=
  (Classical.choose_spec (Classical.choose_spec (lemma5_6 k))).1

private theorem point_bound {u : Space n} (hu : Degree k u) (i : Fin n)
    {x : Real} (hx : Membership.mem (cell X i) x) :
    (u i).eval x ^ 2 <= Cinv k / width X i * cellL2Sq X u i := by
  have b := Classical.choose_spec (Classical.choose_spec (lemma5_6 k))
  apply le_trans _ ((b.2.2 X u hu).1 i).1
  exact le_csSup (isCompact_Icc.bddAbove_image ((u i).continuous.pow 2).continuousOn)
    (Set.mem_image_of_mem _ hx)

private theorem jump_bound {u : Space n} (hu : Degree k u) :
    jumpSq X u <= 4 * Cinv k / X.hx * globalL2Sq X u :=
  ((Classical.choose_spec (Classical.choose_spec (lemma5_6 k))).2.2 X u hu).2.2.2

private def centered (E : Real -> Real) (u p : Space n) : Space n :=
  fun i => p i - HSMul.hSMul (Field.cellMean X E i) (u i)

private theorem centered_eval (E : Real -> Real) (u p : Space n) (i : Fin n) (x : Real) :
    (centered X E u p i).eval x = (p i).eval x - Field.cellMean X E i * (u i).eval x := by
  simp only [centered, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]

private theorem centered_degree {E : Real -> Real} {u p : Space n}
    (hu : Degree k u) (hp : forall i, Projects X k E u i (p i)) :
    Degree k (centered X E u p) := by
  intro i
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp i).1
    ((Polynomial.natDegree_smul_le _ _).trans (hu i)))

-- Orthogonality with the centered projection and 2*a*b <= a^2 + b^2
-- give the squared local contraction estimate without dividing by its norm.
private theorem centered_bound {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (hu : Degree k u) (hp : forall i, Projects X k E u i (p i)) (i : Fin n) :
    cellL2Sq X (centered X E u p) i <=
      (width X i / 2 * fieldNorm X (deriv E)) ^ 2 * cellL2Sq X u i := by
  let w := centered X E u p i
  let D := width X i / 2 * fieldNorm X (deriv E)
  have hc := (ac_cell X h i).continuousOn
  have h1 := (hp i).2 w (centered_degree X hu hp i)
  let a := X.face i.val
  let b := X.face (i.val + 1)
  have hi : IntervalIntegrable (fun x => (p i).eval x * w.eval x) volume a b :=
    ((p i).continuous.mul w.continuous).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => E x * (u i).eval x * w.eval x) volume a b :=
    ((hc.mul (u i).continuous.continuousOn).mul w.continuous.continuousOn).intervalIntegrable
  have h2 : intervalIntegral (fun x => (p i).eval x * w.eval x -
      E x * (u i).eval x * w.eval x) a b volume = 0 := by
    rw [intervalIntegral.integral_sub hi hj]
    exact sub_eq_zero.mpr h1
  have hw : IntervalIntegrable (fun x => w.eval x ^ 2) volume a b :=
    (w.continuous.pow 2).intervalIntegrable a b
  have hu2 : IntervalIntegrable (fun x => D ^ 2 * (u i).eval x ^ 2) volume a b :=
    (continuous_const.mul ((u i).continuous.pow 2)).intervalIntegrable _ _
  have herr : IntervalIntegrable (fun x => 2 * ((p i).eval x * w.eval x -
      E x * (u i).eval x * w.eval x)) volume a b := (hi.sub hj).const_mul _
  have hle : intervalIntegral (fun x => w.eval x ^ 2) a b volume <=
      intervalIntegral (fun x => D ^ 2 * (u i).eval x ^ 2 +
        2 * ((p i).eval x * w.eval x - E x * (u i).eval x * w.eval x)) a b volume := by
    refine intervalIntegral.integral_mono_on (faces X i).le hw (hu2.add herr) ?_
    intro x hx
    have hd : (E x - Field.cellMean X E i) ^ 2 <= D ^ 2 :=
      sq_le_sq.mpr ((deviation X h i hx).trans (le_abs_self D))
    have hz := mul_le_mul_of_nonneg_right hd (sq_nonneg ((u i).eval x))
    dsimp only [w, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [centered_eval]
    nlinarith only [hz, sq_nonneg ((p i).eval x - E x * (u i).eval x)]
  rw [intervalIntegral.integral_add hu2 herr,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2,
    mul_zero, add_zero] at hle
  exact hle

-- The trace inequality (5.47) in squared form, at either endpoint.
private theorem trace_error {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (hu : Degree k u) (hp : forall i, Projects X k E u i (p i))
    (i : Fin n) {x : Real} (hx : Membership.mem (cell X i) x) :
    ((p i).eval x - E x * (u i).eval x) ^ 2 <=
      X.sigma * Cinv k * X.hx * fieldNorm X (deriv E) ^ 2 * cellL2Sq X u i := by
  have hw : 0 < width X i := X.hx_pos.trans_le (X.lower i)
  have hc := Cinv_pos k
  let D := width X i / 2 * fieldNorm X (deriv E)
  have ha := (point_bound X (centered_degree X hu hp) i hx).trans
    (mul_le_mul_of_nonneg_left (centered_bound X h hu hp i) (div_nonneg hc.le hw.le))
  rw [centered_eval] at ha
  have hd : (E x - Field.cellMean X E i) ^ 2 <= D ^ 2 :=
    sq_le_sq.mpr ((deviation X h i hx).trans (le_abs_self D))
  have hb := mul_le_mul hd (point_bound X hu i hx) (sq_nonneg _) (sq_nonneg _)
  calc
    _ <= 4 * (Cinv k / width X i) * D ^ 2 * cellL2Sq X u i := by
      change _ <= Cinv k / width X i * (D ^ 2 * cellL2Sq X u i) at ha
      nlinarith only [ha, hb, sq_nonneg ((p i).eval x - Field.cellMean X E i * (u i).eval x +
        (E x - Field.cellMean X E i) * (u i).eval x)]
    _ = width X i * Cinv k * fieldNorm X (deriv E) ^ 2 * cellL2Sq X u i := by
      unfold D
      field_simp
      ring
    _ <= _ := by
      rw [mul_right_comm X.sigma (Cinv k)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (X.upper i) hc.le)
          (sq_nonneg _)) (cellL2Sq_nonneg X u i)


/-! ### Periodic summation and the drift estimate -/

def Periodic (E : Real -> Real) : Prop := E (xL X) = E (xR X)

private theorem next_face {E : Real -> Real} (he : Periodic X E) (i : Fin n) :
    E (X.face (finRotate n i).val) = E (X.face (i.val + 1)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [finRotate_apply, Fin.val_add_one]
    split
    next h =>
      subst i
      exact he
    next => rfl

private def faceE (E : Real -> Real) (i : Fin n) := E (X.face (i.val + 1))

private def eta (s : DG.Alternating) (E : Real -> Real) (u p : Space n) (i : Fin n) :=
  DG.flux s (DG.trace X p i) - faceE X E i * DG.flux s (DG.trace X u i)

private theorem eta_sum {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (he : Periodic X E) (hu : Degree k u) (hp : forall i, Projects X k E u i (p i))
    (s : DG.Alternating) :
    (Finset.univ.sum fun i => eta X s E u p i ^ 2) <=
      X.sigma * Cinv k * X.hx * fieldNorm X (deriv E) ^ 2 * globalL2Sq X u := by
  unfold globalL2Sq
  cases s with
  | leftRight =>
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      trace_error X h hu hp i (Set.right_mem_Icc.mpr (faces X i).le)
  | rightLeft =>
    rw [<- Equiv.sum_comp (finRotate n) (cellL2Sq X u), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold eta faceE
    rw [<- next_face X he i]
    exact trace_error X h hu hp (finRotate n i)
      (Set.left_mem_Icc.mpr (faces X (finRotate n i)).le)

private theorem energy_nonneg (u : Space n) : 0 <= globalL2Sq X u :=
  Finset.sum_nonneg fun i _ => cellL2Sq_nonneg X u i

-- Cauchy-Schwarz and the jump estimate in Lemma 5.6 give (5.48) before
-- multiplication by mu2 / theta.
private theorem eta_jump {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (he : Periodic X E) (hu : Degree k u) (hp : forall i, Projects X k E u i (p i))
    (s : DG.Alternating) :
    (Finset.univ.sum fun i => eta X s E u p i * jump (DG.trace X u i)) <=
      2 * Real.sqrt X.sigma * Cinv k * fieldNorm X (deriv E) * globalL2Sq X u := by
  have hc := Cinv_pos k
  have hx := X.hx_pos
  have hs := X.sigma_pos
  have hd : 0 <= fieldNorm X (deriv E) := lpNorm_nonneg
  have hr := energy_nonneg X u
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (eta X s E u p)
    (fun i => jump (DG.trace X u i))
  have hm := mul_le_mul (eta_sum X h he hu hp s) (jump_bound X hu)
    (show 0 <= jumpSq X u from Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (hcs.trans hm).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt hs.le]
  field_simp
  ring

private def vol (p u : Space n) (i : Fin n) :=
  intervalIntegral (fun x => (p i).eval x * (u i).derivative.eval x)
    (X.face i.val) (X.face (i.val + 1)) volume

private def left (E : Real -> Real) (u : Space n) (i : Fin n) :=
  E (X.face i.val) * (u i).eval (X.face i.val) ^ 2

private def right (E : Real -> Real) (u : Space n) (i : Fin n) :=
  faceE X E i * (u i).eval (X.face (i.val + 1)) ^ 2

-- (5.45) Integration by parts with an absolutely continuous E. Only its a.e.
-- derivative is bounded, so the integral comparison is also an a.e. statement.
private theorem cell_parts {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (hu : Degree k u) (hp : forall i, Projects X k E u i (p i)) (i : Fin n) :
    right X E u i - left X E u i - 2 * vol X p u i <=
      fieldNorm X (deriv E) * cellL2Sq X u i := by
  let r := u i
  let a := X.face i.val
  let b := X.face (i.val + 1)
  have hc : ContDiff Real 1 (fun x => r.eval x) := by
    refine contDiff_one_iff_deriv.mpr (And.intro (fun x => (r.hasDerivAt x).differentiableAt) ?_)
    have hd : deriv (fun x => r.eval x) = fun x => r.derivative.eval x :=
      funext fun _ => r.deriv
    rw [hd]
    exact r.derivative.continuous
  have hsq : AbsolutelyContinuousOnInterval (fun x => r.eval x ^ 2) a b :=
    (hc.pow 2).contDiffOn.absolutelyContinuousOnInterval
  have hb := (ac_cell X h i).integral_mul_deriv_eq_deriv_mul hsq
  have hd : (fun x => E x * deriv (fun y => r.eval y ^ 2) x) =
      fun x => 2 * (E x * r.eval x * r.derivative.eval x) := by
    funext x
    rw [((r.hasDerivAt x).fun_pow 2).deriv]
    norm_num
    ring
  rw [hd, intervalIntegral.integral_const_mul] at hb
  have htest := (hp i).2 r.derivative
    (r.natDegree_derivative_le.trans ((Nat.sub_le _ _).trans (hu i)))
  have hi : IntervalIntegrable (fun x => deriv E x * r.eval x ^ 2) volume a b :=
    (ac_cell X h i).intervalIntegrable_deriv.mul_continuousOn hsq.continuousOn
  have hj : IntervalIntegrable (fun x => fieldNorm X (deriv E) * r.eval x ^ 2) volume a b :=
    (continuous_const.mul (r.continuous.pow 2)).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_ae_restrict (faces X i).le hi hj (by
    filter_upwards [ae_le_lpNorm_exponent_top h.bounded |>.filter_mono
      (ae_mono (Measure.restrict_mono (inside X i) le_rfl))] with x hx
    rw [Real.norm_eq_abs] at hx
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hle
  unfold right faceE left vol cellL2Sq
  dsimp only [r, a, b] at hb htest hle
  linarith only [hb, htest, hle]

private theorem face_flux {E : Real -> Real} (h : Field.W1Inf X E) (he : Periodic X E)
    (s : DG.Alternating) (u p : Space n) (i : Fin n) :
    2 * (DG.flux s (DG.trace X p i) * jump (DG.trace X u i)) <=
      right X E u i - left X E u (finRotate n i) +
      fieldNorm X E * jump (DG.trace X u i) ^ 2 +
      2 * (eta X s E u p i * jump (DG.trace X u i)) := by
  have hf : abs (faceE X E i) <= fieldNorm X E :=
    field_bound X h i (Set.right_mem_Icc.mpr (faces X i).le)
  have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hf)
    (sq_nonneg (jump (DG.trace X u i)))
  have hp := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hf)
    (sq_nonneg (jump (DG.trace X u i)))
  unfold left
  rw [next_face X he]
  cases s <;> simp only [DG.flux, eta, right, jump, DG.trace, faceE] at *
  next => linarith only [hm]
  next => linarith only [hp]


-- The first term in the right hand side comes from (5.46), the second from (5.48).
private theorem drift {E : Real -> Real} {u p : Space n} (h : Field.W1Inf X E)
    (he : Periodic X E) (hu : Degree k u) (hp : forall i, Projects X k E u i (p i))
    (s : DG.Alternating) :
    DG.Dh X s p u - fieldNorm X E / 2 * jumpSq X u <=
      (1 / 2 + 2 * Real.sqrt X.sigma * Cinv k) * fieldNorm X (deriv E) * globalL2Sq X u := by
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_parts X h hu hp i
  have hf := Finset.sum_le_sum (s := Finset.univ) fun i _ => face_flux X h he s u p i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    <- Finset.mul_sum, Equiv.sum_comp (finRotate n) (left X E u)] at hc hf
  have ht := eta_jump X h he hu hp s
  unfold DG.Dh DG.volumeTerm jumpSq globalL2Sq
  unfold globalL2Sq at ht
  unfold vol at hc
  linarith only [hc, hf, ht]

/-! ### Testing the two diffusion-limit equations -/

private theorem pair_comm (u v : Space n) : pair X u v = pair X v u := by
  unfold pair
  simp_rw [mul_comm ((u _).eval _)]

private theorem pair_self (u : Space n) : pair X u u = globalL2Sq X u := by
  simp only [pair, globalL2Sq, cellL2Sq, pow_two]

private theorem pair_project {u p : Space n} {E : Real -> Real}
    (hp : forall i, Projects X k E u i (p i)) {w : Space n} (hw : Degree k w) :
    fieldPair X E u w = pair X p w :=
  Finset.sum_congr rfl fun i _ => ((hp i).2 (w i) (hw i)).symm

-- The two uses are the microscopic square and the macroscopic time difference.
private theorem square (u v : Space n) (a b : Real) :
    0 <= a ^ 2 * pair X u u + 2 * a * b * pair X v u + b ^ 2 * pair X v v := by
  unfold pair
  simp only [Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  let f := fun x => (u i).eval x
  let g := fun x => (v i).eval x
  have hf : Continuous f := (u i).continuous
  have hg : Continuous g := (v i).continuous
  have ha : IntervalIntegrable (fun x => a ^ 2 * (f x * f x)) volume
      (X.face i.val) (X.face (i.val + 1)) :=
    (continuous_const.mul (hf.mul hf)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun x => 2 * a * b * (g x * f x)) volume
      (X.face i.val) (X.face (i.val + 1)) :=
    (continuous_const.mul (hg.mul hf)).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun x => b ^ 2 * (g x * g x)) volume
      (X.face i.val) (X.face (i.val + 1)) :=
    (continuous_const.mul (hg.mul hg)).intervalIntegrable _ _
  rw [<- intervalIntegral.integral_const_mul, <- intervalIntegral.integral_const_mul,
    <- intervalIntegral.integral_const_mul, <- intervalIntegral.integral_add ha hb,
    <- intervalIntegral.integral_add (ha.add hb) hc]
  apply intervalIntegral.integral_nonneg (faces X i).le
  intro x _
  dsimp only [Pi.add_apply, f, g]
  nlinarith only [sq_nonneg (a * (u i).eval x + b * (v i).eval x)]

/-- The factor 1/2 is part of the jump penalty in (4.1). -/
def penalty (u v : Space n) : Real :=
  (Finset.univ.sum fun i => jump (DG.trace X u i) * jump (DG.trace X v i)) / 2

def mu2 (theta : Real) := moment V (modified V theta) 2

/-- Equations (5.39a,b) at eps = 0. The order q of the velocity flux is arbitrary
because its term has vanished. The field is fixed for the entire evolution. -/
structure Step (k : Nat) (s : DG.Alternating) (E : Real -> Real) (theta sigma_s dt : Real)
    (old u : Space n) (g : Fin nv -> Space n) : Prop where
  old_degree : Degree k old
  degree : Degree k u
  micro_degree : forall j, Degree k (g j)
  macroEq : forall phi : Space n, Degree k phi ->
    (pair X u phi - pair X old phi) / dt +
      (Finset.univ.sum fun j => weight V j * (node V j * DG.Dh X s (g j) phi)) +
      mu2 V theta / (theta * sigma_s) * fieldNorm X E * penalty X u phi = 0
  microEq : forall j, forall psi : Space n, Degree k psi ->
    -(node V j) * DG.DhStar X s u psi * modified V theta j +
      node V j / theta * fieldPair X E u psi * modified V theta j =
        -sigma_s * pair X (g j) psi

-- Equivalent to (5.40)-(5.42) and (5.49) after dropping the dissipation. The two
-- tests g_j and P(E*u) express it as the square of sigma_s*g_j + v_j*M_j*P(E*u)/theta.
private theorem complete_square {theta sigma_s M : Real} (ht : 0 < theta) (hs : 0 < sigma_s)
    (hm : 0 < M) (v Dg Dp gg pg pp : Real)
    (hg : -v * Dg * M + v / theta * pg * M = -sigma_s * gg)
    (hp : -v * Dp * M + v / theta * pp * M = -sigma_s * pg)
    (hq : 0 <= sigma_s ^ 2 * gg + 2 * sigma_s * (v * M / theta) * pg +
      (v * M / theta) ^ 2 * pp) :
    -(v ^ 2 * M / (theta * sigma_s)) * Dp <= v * Dg := by
  apply le_of_mul_le_mul_left _ (mul_pos hs hm)
  have he : sigma_s * M * (v * Dg) - sigma_s * M * (-(v ^ 2 * M / (theta * sigma_s)) * Dp) =
      sigma_s ^ 2 * gg + 2 * sigma_s * (v * M / theta) * pg + (v * M / theta) ^ 2 * pp := by
    field_simp at hg hp
    field_simp
    linear_combination -sigma_s * theta * hg - v * M * hp
  exact sub_nonneg.mp (hq.trans_eq he.symm)

variable {X V} {s : DG.Alternating} {E : Real -> Real} {theta sigma_s dt : Real}
    {old u : Space n} {g : Fin nv -> Space n}

private theorem Step.test_micro (step : Step X V k s E theta sigma_s dt old u g)
    (ht : 0 < theta) (hs : 0 < sigma_s) {p : Space n}
    (hp : forall i, Projects X k E u i (p i)) (j : Fin nv) :
    -(node V j ^ 2 * modified V theta j / (theta * sigma_s)) * DG.Dh X s p u <=
      node V j * DG.Dh X s (g j) u := by
  have hd : Degree k p := fun i => (hp i).1
  have h1 := step.microEq j (g j) (step.micro_degree j)
  have h2 := step.microEq j p hd
  rw [<- DG.lemma5_3, pair_project X hp (step.micro_degree j)] at h1
  rw [<- DG.lemma5_3, pair_project X hp hd, pair_comm X (g j) p] at h2
  exact complete_square ht hs (modified_pos V ht j) _ _ _ _ _ _ h1 h2 (square X (g j) p _ _)


private theorem Step.test_macro (step : Step X V k s E theta sigma_s dt old u g)
    (ht : 0 < theta) (hs : 0 < sigma_s) {p : Space n}
    (hp : forall i, Projects X k E u i (p i)) :
    (pair X u u - pair X old u) / dt <= mu2 V theta / (theta * sigma_s) *
      (DG.Dh X s p u - fieldNorm X E / 2 * jumpSq X u) := by
  have bal := step.macroEq u step.degree
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (step.test_micro ht hs hp j) (hv_pos V).le
  have eq : (Finset.univ.sum fun j => hv V *
      (-(node V j ^ 2 * modified V theta j / (theta * sigma_s)) * DG.Dh X s p u)) =
      -(mu2 V theta / (theta * sigma_s)) * DG.Dh X s p u := by
    unfold mu2 moment mean
    rw [Finset.sum_div, <- Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold weight
    ring
  have hpen : penalty X u u = jumpSq X u / 2 := by
    simp only [penalty, jumpSq, pow_two]
  rw [eq] at hsum
  rw [hpen] at bal
  unfold weight at bal
  linarith only [bal, hsum]

/-- Cinv is chosen in Lemma 5.6 before the mesh. The only mesh parameter
in C4 is the fixed quasi-uniformity constant sigma. -/
def C4 (k : Nat) (sigma : Real) : Real :=
  Moments.C1 * (1 / 2 + 2 * Real.sqrt sigma * Cinv k)

theorem C4_pos (k : Nat) (sigma : Real) : 0 < C4 k sigma := by
  have hc := Cinv_pos k
  unfold C4 Moments.C1
  positivity

private theorem mu2_nonneg (V : Grid nv) (ht : 0 < theta) : 0 <= mu2 V theta :=
  Finset.sum_nonneg (s := Finset.univ) fun j _ =>
    mul_nonneg (hv_pos V).le (mul_nonneg (sq_nonneg (node V j)) (modified_pos V ht j).le)

private theorem pair_diff (X : Mesh n) (u v : Space n) :
    2 * (pair X u u - pair X v u) =
      globalL2Sq X u - globalL2Sq X v + globalL2Sq X (u - v) := by
  unfold globalL2Sq pair
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold cellL2Sq
  simp only [Pi.sub_apply, Polynomial.eval_sub]
  let a := X.face i.val
  let b := X.face (i.val + 1)
  have hu : IntervalIntegrable (fun x => (u i).eval x ^ 2) volume a b :=
    ((u i).continuous.pow 2).intervalIntegrable _ _
  have hv : IntervalIntegrable (fun x => (v i).eval x ^ 2) volume a b :=
    ((v i).continuous.pow 2).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun x => (v i).eval x * (u i).eval x) volume a b :=
    ((v i).continuous.mul (u i).continuous).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun x => ((u i).eval x - (v i).eval x) ^ 2) volume a b :=
    (((u i).continuous.sub (v i).continuous).pow 2).intervalIntegrable _ _
  simp only [<- pow_two]
  rw [<- intervalIntegral.integral_sub hu hm, <- intervalIntegral.integral_const_mul,
    <- intervalIntegral.integral_sub hu hv, <- intervalIntegral.integral_add (hu.sub hv) hd]
  apply intervalIntegral.integral_congr
  intro x _
  ring

/-- The unabridged energy inequality retains the squared time increment.
No time step upper bound is needed for this estimate. -/
theorem Step.energy (step : Step X V k s E theta sigma_s dt old u g)
    (h : Field.W1Inf X E) (he : Periodic X E) (ht : 0 < theta)
    (hv : Velocity.hv V <= Moments.hv1 theta) (hs : 0 < sigma_s) (hd : 0 < dt) :
    (globalL2Sq X u - globalL2Sq X old + globalL2Sq X (u - old)) / (2 * dt) <=
      C4 k X.sigma / sigma_s * fieldNorm X (deriv E) * globalL2Sq X u := by
  choose p hp using fun i => project_cell X h u i k
  have hm := mu2_nonneg V ht
  have hc := Cinv_pos k
  have hL : 0 <= fieldNorm X (deriv E) := lpNorm_nonneg
  have hr := energy_nonneg X u
  have h2 : mu2 V theta <= Moments.C1 * theta := Moments.corollary3_4 V ht hv
  rw [<- pair_diff]
  calc
    _ = (pair X u u - pair X old u) / dt := by field_simp
    _ <= _ := step.test_macro ht hs hp
    _ <= _ := mul_le_mul_of_nonneg_left (drift X h he step.degree hp s)
      (div_nonneg hm (mul_pos ht hs).le)
    _ <= Moments.C1 * theta / (theta * sigma_s) *
        ((1 / 2 + 2 * Real.sqrt X.sigma * Cinv k) * fieldNorm X (deriv E) *
          globalL2Sq X u) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (mul_pos ht hs).le)
        (by positivity)
    _ = _ := by
      unfold C4
      field_simp


/-! ### Time step restriction and exponential growth -/

/-- Product form of the CFL condition. A constant field needs no upper bound on dt. -/
def CFL (X : Mesh n) (k : Nat) (E : Real -> Real) (sigma_s dt : Real) : Prop :=
  4 * C4 k X.sigma * dt * fieldNorm X (deriv E) <= sigma_s

theorem cfl_iff (hL : 0 < fieldNorm X (deriv E)) :
    Iff (CFL X k E sigma_s dt)
      (dt <= sigma_s / (4 * C4 k X.sigma * fieldNorm X (deriv E))) := by
  have hc := C4_pos k X.sigma
  unfold CFL
  rw [le_div_iff_of_pos (by positivity)]
  ring_nf

private theorem explicit_bound {a b d r t : Real} (ht : 0 < t) (ha : 0 <= a) (hd : 0 <= d)
    (hr : 0 <= r) (hc : r * t <= 1)
    (h : (b - a + d) / (2 * t) <= r / 4 * b) :
    b <= (1 + r * t) * a := by
  have hb : (1 - r * t / 2) * b <= a := by
    have h' := (div_le_iff_of_pos (by positivity : 0 < 2 * t)).mp h
    linarith only [h', hd]
  refine le_of_mul_le_mul_left (hb.trans ?_) (show 0 < 1 - r * t / 2 by linarith)
  have hp := mul_nonneg (mul_nonneg hr ht.le) (sub_nonneg.mpr hc)
  linarith only [mul_nonneg hp ha]

/-- Proposition 5.10 in the notation of Definition 5.1. The time cap and
growth rate have no dependence on the velocity or spatial step sizes. -/
theorem growth (h : Field.W1Inf X E) (he : Periodic X E)
    (ht : 0 < theta) (hv : Velocity.hv V <= Moments.hv1 theta)
    (hs : 0 < sigma_s) (hd : 0 < dt) (hc : CFL X k E sigma_s dt)
    (s : DG.Alternating) (rho : Nat -> Space n) (g : Nat -> Fin nv -> Space n) (T : Real)
    (steps : forall j : Nat, (j + 1 : Real) * dt <= T ->
      Step X V k s E theta sigma_s dt (rho j) (rho (j + 1)) (g (j + 1))) :
    Energy.Growth (fun j => globalL2Sq X (rho j)) dt
      (4 * C4 k X.sigma * fieldNorm X (deriv E) / sigma_s) T := by
  let r := 4 * C4 k X.sigma * fieldNorm X (deriv E) / sigma_s
  have hL : 0 <= fieldNorm X (deriv E) := lpNorm_nonneg
  have hC := C4_pos k X.sigma
  have hr : 0 <= r := by unfold r; positivity
  have hcap : r * dt <= 1 := by
    unfold r
    rw [div_mul_eq_mul_div, div_le_one hs, mul_right_comm]
    exact hc
  have step (j : Nat) (hj : (j + 1 : Real) * dt <= T) :
      globalL2Sq X (rho (j + 1)) <= (1 + r * dt) * globalL2Sq X (rho j) := by
    have hb := (steps j hj).energy h he ht hv hs hd
    refine explicit_bound hd (energy_nonneg X _) (energy_nonneg X (rho (j + 1) - rho j))
      hr hcap (hb.trans_eq ?_)
    unfold r
    ring
  change Energy.Growth _ dt r T
  rcases hr.eq_or_lt with hz | hp
  next =>
    rw [<- hz] at step
    simp only [zero_mul, add_zero, one_mul] at step
    intro j hj
    rw [<- hz]
    simp only [zero_mul, add_zero, one_mul, Real.exp_zero]
    refine And.intro (step j hj) ?_
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Nat.cast_succ] at hj
      exact (step j (by linarith)).trans (ih (by linarith))
  next =>
    exact Energy.growth_of_step hd hp (energy_nonneg X _) step

/-- Proposition 5.10 with the time step and both bounds written as in the paper.
The time step hypothesis is only needed when the derivative norm is positive. -/
theorem proposition5_10 (h : Field.W1Inf X E) (he : Periodic X E)
    (ht : 0 < theta) (hv : Velocity.hv V <= Moments.hv1 theta)
    (hs : 0 < sigma_s) (hd : 0 < dt)
    (hc : 0 < fieldNorm X (deriv E) ->
      dt <= sigma_s / (4 * C4 k X.sigma * fieldNorm X (deriv E)))
    (s : DG.Alternating) (rho : Nat -> Space n) (g : Nat -> Fin nv -> Space n) (T : Real)
    (steps : forall j : Nat, (j + 1 : Real) * dt <= T ->
      Step X V k s E theta sigma_s dt (rho j) (rho (j + 1)) (g (j + 1))) :
    forall j : Nat, (j + 1 : Real) * dt <= T ->
      And (globalL2Sq X (rho (j + 1)) <=
        (1 + 4 * C4 k X.sigma * dt * fieldNorm X (deriv E) / sigma_s) * globalL2Sq X (rho j))
      ((1 + 4 * C4 k X.sigma * dt * fieldNorm X (deriv E) / sigma_s) * globalL2Sq X (rho j) <=
        Real.exp (4 * C4 k X.sigma * T * fieldNorm X (deriv E) / sigma_s) *
          globalL2Sq X (rho 0)) := by
  have cap : CFL X k E sigma_s dt := by
    rcases (show 0 <= fieldNorm X (deriv E) from lpNorm_nonneg).eq_or_lt with hz | hp
    next =>
      unfold CFL
      rw [<- hz, mul_zero]
      exact hs.le
    next => exact (cfl_iff hp).mpr (hc hp)
  intro j hj
  have result := growth h he ht hv hs hd cap s rho g T steps j hj
  have scale (t : Real) :
      4 * C4 k X.sigma * fieldNorm X (deriv E) / sigma_s * t =
        4 * C4 k X.sigma * t * fieldNorm X (deriv E) / sigma_s := by ring
  rw [scale dt, scale T] at result
  exact result

#check proposition5_10

end SBE.Section5.P510

end
