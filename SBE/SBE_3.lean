/-
  Pan, Cai and Xiong, Section 3 (draft XT12-19, pp. 4-6).
  Tested with Lean and Mathlib v4.37.1. Variable names use ASCII.

  Guide
    Spatial       Mesh, traces, cellwise L2 projection and Corollary 3.1
    Velocity      Midpoint grid, symmetry and quadrature
    Kinetic       Gaussian, weighted product, projection and (3.2)-(3.6)
    Discrete      Weighted sums, normalized samples and Assumption 3.2
    Ratios        Neighbor estimate (Corollary 3.3)
    Moments       Uniform moment bounds (Corollaries 3.4 and 3.5)
    Quadrature    Full-line limits for the two approximate moments

  Fin n starts at 0. Index i in the file corresponds to j = i + 1 in the paper.
  Start with Spatial.jump_normals, then Spatial.cell_pythagoras and
  Spatial.corollary3_1. For the analytic conditions see Kinetic.State.Regular.
  The discrete estimates use Discrete.modified, the normalized Gaussian.
  Separate from those bounds, Quadrature.Refinement describes the two limits.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open MeasureTheory
noncomputable section
namespace SBE.Section3
set_option autoImplicit false

/-! ### 3.1. Space discretization -/
namespace Spatial

-- face i is x_(i+1/2). Only face 0 through face n are used.
structure Mesh (n : Nat) where
  positive : 0 < n
  face : Nat -> Real
  hx : Real
  sigma : Real
  hx_pos : 0 < hx
  sigma_pos : 0 < sigma
  lower : forall i : Fin n, hx <= face (i.val + 1) - face i.val
  attained : Exists fun i : Fin n => hx = face (i.val + 1) - face i.val
  upper : forall i : Fin n, face (i.val + 1) - face i.val <= sigma * hx

variable {n : Nat} (X : Mesh n)

def xL := X.face 0
def xR := X.face n

-- Standard L^r class and norm on the whole interval, including r = infinity.
abbrev SpatialLp (r : ENNReal) := Lp Real r (volume.restrict (Set.Icc (xL X) (xR X)))
def lrNorm (r : ENNReal) (u : SpatialLp X r) : Real := norm u

def width (i : Fin n) := X.face (i.val + 1) - X.face i.val
def cell (i : Fin n) := Set.Icc (X.face i.val) (X.face (i.val + 1))

theorem quasiUniform (i j : Fin n) :
  width X i / width X j <= X.sigma := by
  have hj : X.hx <= width X j := X.lower j
  have hpos : 0 < width X j := X.hx_pos.trans_le hj
  field_simp
  rw [mul_comm (width X j)]
  exact (X.upper i).trans (mul_le_mul_of_nonneg_left hj X.sigma_pos.le)

#check quasiUniform
-- Values at an interface come from two different polynomial representatives.
-- In particular, do not evaluate an L2 equivalence class at a single face.
structure Trace where
  minus : Real
  plus : Real

def average (u : Trace) : Real := (u.plus + u.minus) / 2
def jump (u : Trace) : Real := u.minus - u.plus

theorem jump_normals (u : Trace) :
    u.plus * (-1) + u.minus * 1 = jump u := by
  unfold jump
  ring

-- theorem jump_test (u1 u2 : Trace) :
--     u1.plus * u2.plus * (-1) + u1.minus * u2.minus =
--     jump u1 * average u2 + jump u2 * average u1  := by
--   unfold jump average
--   ring

-- The broken L2 space is a collection of cellwise L2 classes. Its spatial
-- L2 norm is the square root of the sum of the cell energies.
def dx (i : Fin n) : Measure Real := volume.restrict (cell X i)
abbrev CellL2 (i : Fin n) := Lp Real 2 (dx X i)
abbrev Broken := (i : Fin n) -> CellL2 X i

def spaceNorm (u : Broken X) : Real :=
  Real.sqrt (Finset.univ.sum fun i => norm (u i) ^ 2)

def monomial (i : Fin n) (d : Nat) : CellL2 X i := by
  have hc : Continuous (fun x : Real => x ^ d) := continuous_id.pow d
  have hm : MemLp (fun x : Real => x ^ d) 2 (dx X i) := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (hc.pow 2).continuousOn
  exact hm.toLp _

-- The real span of 1, x, ..., x^k on a single cell.
def polySpace (k : Nat) (i : Fin n) : Submodule Real (CellL2 X i) :=
  Submodule.span Real (Set.range fun d : Fin (k+1) => monomial X i d.val)

instance polyFinite (k : Nat) (i : Fin n) :
    FiniteDimensional Real (polySpace X k i) :=
  FiniteDimensional.span_of_finite Real (Set.finite_range _)

def inVh (k : Nat) (u : Broken X) : Prop :=
  forall i : Fin n, Membership.mem (polySpace X k i) (u i)

-- Coefficient representation used for point traces. Cell i has coefficients
-- c i 0 through c i k in increasing powers of x.
abbrev Coeff (n k : Nat) := Fin n -> Fin (k+1) -> Real

def evalCell {k : Nat} (c : Coeff n k) (i : Fin n) (x : Real) : Real :=
  Finset.univ.sum fun d => c i d * x ^ d.val

structure InteriorFace (n : Nat) where
  left : Fin n
  right : Fin n
  adjacent : left.val + 1 = right.val

def traceAt {k : Nat} (c : Coeff n k) (e : InteriorFace n) : Trace :=
  let x := X.face e.right.val
  Trace.mk (evalCell c e.left x) (evalCell c e.right x)

def toBroken {k : Nat} (c : Coeff n k) : Broken X :=
  fun i => Finset.univ.sum fun d => SMul.smul (c i d) (monomial X i d.val)

theorem toBroken_inVh {k : Nat} (c : Coeff n k) : inVh X k (toBroken X c) := by
  intro i
  apply (polySpace X k i).sum_mem
  intro d _
  apply (polySpace X k i).smul_mem
  exact Submodule.subset_span (Set.mem_range_self d)

def proj (k : Nat) (u : Broken X) : Broken X :=
  fun i => (polySpace X k i).starProjection (u i)

theorem proj_inVh (k : Nat) (u : Broken X) : inVh X k (proj X k u) := by
  intro i
  exact (polySpace X k i).starProjection_apply_mem (u i)

theorem proj_fixes {k : Nat} {u : Broken X} (hu : inVh X k u) : proj X k u = u := by
  funext i
  exact Submodule.starProjection_eq_self_iff.mpr (hu i)

theorem proj_twice (k : Nat) (u : Broken X) : proj X k (proj X k u) = proj X k u :=
  proj_fixes X (proj_inVh X k u)

-- Equation (3.1) for every cell and every test function in V_h^k.
theorem eq3_1 (k : Nat) (u phi : Broken X) (hphi : inVh X k phi) (i : Fin n) :
    integral (dx X i) (fun x => u i x * phi i x) =
    integral (dx X i) (fun x => proj X k u i x * phi i x) := by
  have h : inner Real (u i - proj X k u i) (phi i) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := polySpace X k i) _ _ (hphi i)
  rw [inner_sub_left, sub_eq_zero] at h
  simpa only [L2.inner_def, Real.inner_apply] using h

-- Pythagoras on each element is the reason for both contractions.
theorem cell_pythagoras (k : Nat) (u : Broken X) (i : Fin n) :
    norm (proj X k u i) ^ 2 + norm (u i - proj X k u i) ^ 2 = norm (u i) ^ 2 := by
  have h : inner Real (u i - proj X k u i) (proj X k u i) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := polySpace X k i) _ _ (proj_inVh X k u i)
  rw [inner_sub_left] at h
  rw [real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem corollary3_1 (k : Nat) (u : Broken X) :
    And (spaceNorm X (proj X k u) <= spaceNorm X u)
        (spaceNorm X (u - proj X k u) <= spaceNorm X u) := by
  constructor
  next =>
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (cell_pythagoras X k u i)
  next =>
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (cell_pythagoras X k u i)

-- Connect a single spatial L2 function on [xL,xR] to the broken representation.
theorem ordered_faces {i j : Nat} (hij : i <= j) (hj : j <= n) :
    X.face i <= X.face j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hk : k < n := hj
    have hu : X.hx <= X.face (k+1) - X.face k := X.lower (Fin.mk k hk)
    exact (ih hk.le).trans (by linarith [X.hx_pos])

theorem restrict_mem (u : SpatialLp X 2) (i : Fin n) : MemLp u 2 (dx X i) := by
  apply (Lp.memLp u).mono_measure
  exact Measure.restrict_mono (Set.Icc_subset_Icc
    (ordered_faces X (Nat.zero_le i.val) i.isLt.le) (ordered_faces X i.isLt le_rfl)) le_rfl

def splitL2 (u : SpatialLp X 2) : Broken X :=
  fun i => (restrict_mem X u i).toLp _

private theorem l2_norm_sq {m : Measure Real} (u : Lp Real 2 m) :
    norm u ^ 2 = integral m (fun x => u x ^ 2) := by
  rw [(real_inner_self_eq_norm_sq _).symm, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

theorem split_isometry (u : SpatialLp X 2) : spaceNorm X (splitL2 X u) = norm u := by
  let I := fun k => intervalIntegral (fun x => u x ^ 2) (X.face k) (X.face (k+1)) volume
  have he (i : Fin n) : norm (splitL2 X u i) ^ 2 = I i.val := by
    rw [l2_norm_sq]
    have h : integral (dx X i) (fun x => splitL2 X u i x ^ 2) =
        integral (dx X i) (fun x => u x ^ 2) :=
      integral_congr_ae ((restrict_mem X u i).coeFn_toLp.pow_const 2)
    rw [h]
    unfold I dx cell
    rw [intervalIntegral.integral_of_le (ordered_faces X (Nat.le_succ _) i.isLt),
      integral_Icc_eq_integral_Ioc]
  have hi : forall k, k < n ->
      IntervalIntegrable (fun x => u x ^ 2) volume (X.face k) (X.face (k+1)) := by
    intro k hk
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le
      (ordered_faces X (Nat.le_succ k) hk)).mpr
    exact (restrict_mem X u (Fin.mk k hk)).integrable_sq
  unfold spaceNorm
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range I n]
  unfold I
  rw [intervalIntegral.sum_integral_adjacent_intervals hi,
    intervalIntegral.integral_of_le (ordered_faces X (Nat.zero_le n) le_rfl)]
  have heq : norm u ^ 2 = integral (volume.restrict (Set.Ioc (X.face 0) (X.face n)))
      (fun x => u x ^ 2) := by
    rw [l2_norm_sq, integral_Icc_eq_integral_Ioc]
    rfl
  rw [heq.symm, Real.sqrt_sq (norm_nonneg u)]

theorem corollary3_1_global (k : Nat) (u : SpatialLp X 2) :
    And (spaceNorm X (proj X k (splitL2 X u)) <= norm u)
        (spaceNorm X (splitL2 X u - proj X k (splitL2 X u)) <= norm u) := by
  simpa only [split_isometry] using corollary3_1 X k (splitL2 X u)

end Spatial

/-! ### 3.1. Velocity discretization -/
namespace Velocity

structure Grid (n : Nat) where
  size_pos : 0 < n
  vmax : Real
  vmax_pos : 0 < vmax

variable {n : Nat} (V : Grid n)

def hv : Real := 2 * V.vmax / (n : Real)
def face (k : Nat) : Real := -V.vmax + k * hv V
def node (i : Fin n) : Real := -V.vmax + ((i.val : Real) + 1/2) * hv V
def weight (_i : Fin n) := hv V
abbrev Values (n : Nat) := Fin n -> Real

def mean (f : Values n) : Real := Finset.univ.sum fun i => weight V i * f i

theorem hv_pos : 0 < hv V := by
  have hn := V.size_pos
  have hV := V.vmax_pos
  unfold hv
  positivity
#check hv_pos
theorem length_eq : (n : Real) * hv V = 2 * V.vmax := by
  have hn : (0 : Real) < n := by exact_mod_cast V.size_pos
  unfold hv
  field_simp

theorem first_face : face V 0 = -V.vmax := by simp [face]
theorem last_face : face V n = V.vmax := by
  rw [face, length_eq]
  ring

theorem faces (i : Fin n) :
    And (face V i.val = node V i - hv V / 2)
        (face V (i.val + 1) = node V i + hv V / 2) := by
  unfold face node
  push_cast
  constructor <;> ring

theorem adjacent (i j : Fin n) (hij : j.val = i.val + 1) :
    node V j - node V i = hv V := by
  unfold node
  rw [hij]
  push_cast
  ring

theorem node_bound (i : Fin n) : abs (node V i) <= V.vmax := by
  have hi : (i.val : Real) + 1 <= (n : Real) := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi (hv_pos V).le
  rw [length_eq] at h
  have hstep := hv_pos V
  have hi0 : 0 <= (i.val : Real) * hv V := by positivity
  unfold node
  rw [abs_le]
  constructor <;> linarith

theorem reflected (i : Fin n) : node V i.rev = -node V i := by
  unfold node
  rw [Fin.val_rev, Nat.cast_sub i.isLt]
  push_cast
  linarith [length_eq V]

theorem mean_odd (f : Values n) (hf : forall i : Fin n, f i.rev = -f i) :
    mean V f = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => hv V * f i)
  change (Finset.univ.sum fun i : Fin n => hv V * f i.rev) = mean V f at h
  simp only [hf, mul_neg, Finset.sum_neg_distrib] at h
  change -mean V f = mean V f at h
  linarith

theorem mean_sub (f g : Values n) :
    mean V (fun i => f i - g i) = mean V f - mean V g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_scale (c : Real) (f : Values n) :
    mean V (fun i => c * f i) = c * mean V f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Velocity

/-! ### 3.2. The continuous Maxwellian and its moments -/
namespace Kinetic
open Filter

abbrev Profile := Real -> Real
def mass (f : Profile) : Real := integral volume f
def prefactor (theta : Real) : Real := 1 / Real.sqrt (2 * Real.pi * theta)
def maxwell (theta v : Real) : Real :=
  prefactor theta * Real.exp (-(1 / (2 * theta)) * v ^ 2)

variable {theta : Real}

theorem prefactor_pos (ht : 0 < theta) : 0 < prefactor theta := by
  unfold prefactor
  positivity

theorem maxwell_pos (ht : 0 < theta) (v : Real) : 0 < maxwell theta v :=
  mul_pos (prefactor_pos ht) (Real.exp_pos _)

theorem maxwell_even (theta v : Real) : maxwell theta (-v) = maxwell theta v := by
  simp only [maxwell, neg_sq]

theorem integrable_M (ht : 0 < theta) : Integrable (maxwell theta) :=
  (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * theta) by positivity)).const_mul _

theorem integrable_vM (ht : 0 < theta) :
    Integrable (fun v => v * maxwell theta v) := by
  have h := (integrable_mul_exp_neg_mul_sq (show 0 < 1 / (2 * theta) by positivity)).const_mul
    (prefactor theta)
  simp only [maxwell, mul_left_comm _ (prefactor theta)]
  exact h

theorem mass_M (ht : 0 < theta) : mass (maxwell theta) = 1 := by
  unfold mass maxwell prefactor
  rw [integral_const_mul, integral_gaussian]
  have hid : Real.pi / (1 / (2 * theta)) = 2 * Real.pi * theta := by
    field_simp
  rw [hid]
  have hs : 0 < Real.sqrt (2 * Real.pi * theta) := by positivity
  field_simp

theorem mass_vM (theta : Real) : mass (fun v => v * maxwell theta v) = 0 := by
  have h := integral_neg_eq_self (fun v => v * maxwell theta v) volume
  simp only [maxwell_even, neg_mul, integral_neg] at h
  unfold mass
  linarith

-- The derivative used between equations (3.5) and (3.6).
theorem deriv_M (theta v : Real) :
    HasDerivAt (maxwell theta) (-(v/theta) * maxwell theta v) v := by
  have h := (((hasDerivAt_pow 2 v).const_mul (-(1 / (2 * theta)))).exp).const_mul
    (prefactor theta)
  unfold maxwell
  convert h using 1
  norm_num
  ring

-- The continuous reference values in Corollaries 3.4 and 3.5.
-- Integrate the derivative of theta * v * M. Both it and its derivative are L1.
theorem continuous_second (ht : 0 < theta) :
    mass (fun v => v ^ 2 * maxwell theta v) = theta := by
  have hi : Integrable (fun v => v ^ 2 * maxwell theta v) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq
      (show 0 < 1 / (2 * theta) by positivity) (show (-1 : Real) < 2 by norm_num)).const_mul
      (prefactor theta)
    simp only [Real.rpow_two] at h
    simp only [maxwell, mul_left_comm _ (prefactor theta)]
    exact h
  have hd (v : Real) :
      HasDerivAt (fun x => theta * (x * maxwell theta x))
        (theta * maxwell theta v - v ^ 2 * maxwell theta v) v := by
    convert ((hasDerivAt_id' v).mul (deriv_M theta v)).const_mul theta using 1
    field_simp
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((integrable_M ht).const_mul theta).sub hi) ((integrable_vM ht).const_mul theta)
  rw [integral_sub ((integrable_M ht).const_mul theta) hi, integral_const_mul] at h
  unfold mass
  have hm := mass_M ht
  unfold mass at hm
  rw [hm] at h
  linarith

-- Integrate -theta * M' on the positive half-line, then use evenness.
theorem continuous_abs (ht : 0 < theta) :
    mass (fun v => abs v * maxwell theta v) = Real.sqrt (2 * theta / Real.pi) := by
  have hd (v : Real) :
      HasDerivAt (fun x => -theta * maxwell theta x) (v * maxwell theta v) v := by
    convert (deriv_M theta v).const_mul (-theta) using 1
    field_simp
  have hz : Tendsto (fun x => -theta * maxwell theta x) atTop (nhds 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (show Ne (2 : Nat) 0 by decide)).const_mul_atTop_of_neg
        (show -(1 / (2 * theta)) < 0 by exact neg_lt_zero.mpr (by positivity)))
    simpa only [Function.comp_def, mul_zero, maxwell] using
      (h.const_mul (prefactor theta)).const_mul (-theta)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => hd x) (integrable_vM ht).integrableOn hz
  have habs := integral_comp_abs (f := fun x => x * maxwell theta x)
  rw [he] at habs
  unfold mass maxwell
  unfold maxwell at habs
  simp only [sq_abs, ne_eq, not_false_eq_true, zero_pow, OfNat.ofNat_ne_zero,
    mul_zero, Real.exp_zero, mul_one] at habs
  rw [habs]
  symm
  have hs : 0 < Real.sqrt (2 * Real.pi * theta) := by positivity
  unfold prefactor
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by
    simp only [zero_sub, neg_mul, neg_neg]
    positivity)).mpr
  rw [show (2 * (0 - -theta * (1 / Real.sqrt (2 * Real.pi * theta)))) ^ 2 =
      (2 * theta) ^ 2 / (Real.sqrt (2 * Real.pi * theta)) ^ 2 by ring]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-! ### 3.2. Weighted projection and micro-macro splitting -/

-- Equation (3.2). The weighted L2 condition says f / sqrt(M) is in ordinary L2.
def inWeighted (theta : Real) (f : Profile) : Prop :=
  MemLp (fun v => f v / Real.sqrt (maxwell theta v)) 2 volume

def weighted (theta : Real) (f g : Profile) : Real :=
  mass (fun v => f v * g v / maxwell theta v)

theorem weighted_integrable {f g : Profile} (ht : 0 < theta)
    (hf : inWeighted theta f) (hg : inWeighted theta g) :
    Integrable (fun v => f v * g v / maxwell theta v) := by
  unfold inWeighted at hf hg
  have hh := hf.integrable_mul hg
  simp only [Pi.mul_def, div_mul_div_comm, Real.mul_self_sqrt (maxwell_pos ht _).le] at hh
  exact hh

theorem weighted_M_mem (ht : 0 < theta) : inWeighted theta (maxwell theta) := by
  have he : (fun v => maxwell theta v / Real.sqrt (maxwell theta v)) =
      (fun v => Real.sqrt (maxwell theta v)) := by
    funext v
    have hs := Real.sqrt_pos_of_pos (maxwell_pos ht v)
    field_simp
    exact (Real.sq_sqrt (maxwell_pos ht v).le).symm
  unfold inWeighted
  rw [he]
  have hc : Continuous (fun v => Real.sqrt (maxwell theta v)) := by
    unfold maxwell
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simpa only [Real.sq_sqrt (maxwell_pos ht _).le] using integrable_M ht

theorem weighted_L1 {f : Profile} (ht : 0 < theta) (hf : inWeighted theta f) :
    Integrable f := by
  have h := weighted_integrable ht hf (weighted_M_mem ht)
  have he : (fun v => f v * maxwell theta v / maxwell theta v) = f := by
    funext v
    have hpos := maxwell_pos ht v
    field_simp
  rwa [he] at h

theorem eq3_2_mass (ht : 0 < theta) (f : Profile) :
    weighted theta f (maxwell theta) = mass f := by
  unfold weighted
  apply congrArg mass
  funext v
  have hpos := maxwell_pos ht v
  field_simp

def project (theta : Real) (f : Profile) : Profile :=
  fun v => mass f * maxwell theta v
def perp (theta : Real) (f : Profile) : Profile :=
  fun v => f v - project theta f v
def micro (theta eps : Real) (f : Profile) : Profile :=
  fun v => perp theta f v / eps
-- Isotropic collision in Section 2, Q(f) = rho M - f.
def collision (theta : Real) (f : Profile) : Profile :=
  fun v => project theta f v - f v

theorem project_mem (ht : 0 < theta) (f : Profile) :
    inWeighted theta (project theta f) := by
  have hm := weighted_M_mem ht
  unfold inWeighted at hm
  unfold inWeighted project
  simp only [mul_div_assoc]
  exact hm.const_mul _

theorem micro_mem (ht : 0 < theta) {f : Profile} (hf : inWeighted theta f)
    (eps : Real) : inWeighted theta (micro theta eps f) := by
  have hp := project_mem ht f
  unfold inWeighted at hf hp
  have h := (hf.sub hp).const_mul (1 / eps)
  have he : (fun v => micro theta eps f v / Real.sqrt (maxwell theta v)) =
      (fun v => (1 / eps) * (f v / Real.sqrt (maxwell theta v) -
        project theta f v / Real.sqrt (maxwell theta v))) := by
    funext v
    unfold micro perp
    ring
  unfold inWeighted
  rw [he]
  exact h

theorem project_linear (theta a b : Real) {f g : Profile}
    (hf : Integrable f) (hg : Integrable g) :
    project theta (fun v => a * f v + b * g v) =
      fun v => a * project theta f v + b * project theta g v := by
  funext v
  unfold project mass
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]
  ring

theorem projection_formula (ht : 0 < theta) (f : Profile) (v : Real) :
    project theta f v = weighted theta f (maxwell theta) /
      weighted theta (maxwell theta) (maxwell theta) * maxwell theta v := by
  rw [eq3_2_mass ht, eq3_2_mass ht, mass_M ht, div_one]
  rfl

theorem mass_project (ht : 0 < theta) (f : Profile) :
    mass (project theta f) = mass f := by
  change integral volume (fun v => mass f * maxwell theta v) = mass f
  rw [integral_const_mul, show integral volume (maxwell theta) = 1 from mass_M ht, mul_one]

theorem project_twice (ht : 0 < theta) (f : Profile) :
    project theta (project theta f) = project theta f := by
  funext v
  exact congrArg (fun c => c * maxwell theta v) (mass_project ht f)

theorem mass_perp (ht : 0 < theta) {f : Profile} (hf : Integrable f) :
    mass (perp theta f) = 0 := by
  have hp : Integrable (project theta f) := (integrable_M ht).const_mul _
  unfold mass perp
  rw [integral_sub hf hp]
  exact sub_eq_zero.mpr (mass_project ht f).symm

theorem orthogonal (ht : 0 < theta) {f : Profile} (hf : inWeighted theta f) :
    weighted theta (perp theta f) (maxwell theta) = 0 := by
  rw [eq3_2_mass ht, mass_perp ht (weighted_L1 ht hf)]

theorem collision_conserves (ht : 0 < theta) {f : Profile} (hf : Integrable f) :
    mass (collision theta f) = 0 := by
  have hp : Integrable (project theta f) := (integrable_M ht).const_mul _
  unfold mass collision
  rw [integral_sub hp hf]
  exact sub_eq_zero.mpr (mass_project ht f)

-- (3.3) Division by eps is used only when eps is nonzero.
theorem eq3_3 (ht : 0 < theta) {eps : Real} (he : 0 < eps)
    {f : Profile} (hf : inWeighted theta f) :
    And (forall v, f v = mass f * maxwell theta v + eps * micro theta eps f v)
        (mass (micro theta eps f) = 0) := by
  constructor
  next =>
    intro v
    unfold micro perp project
    field_simp
    ring
  next =>
    unfold micro mass
    rw [integral_div, show integral volume (perp theta f) = 0 from
      mass_perp ht (weighted_L1 ht hf), zero_div]

/-! ### 3.2. From the kinetic equation (1.1) to (3.4)-(3.6)

All constants and the electric field are evaluated at a fixed (x,t). The
functions rho x t and g x t v below are actual functions, so dt, dx and dv
are ordinary one-variable derivatives. The Regular hypotheses below are
one sufficient classical regime for the integrations and differentiations.
-/

def Dominated (D : Real -> Profile) (y : Real) : Prop :=
  And (AEStronglyMeasurable (D y) volume)
    (Exists fun r : Real => And (0 < r)
      (Exists fun b : Profile => And (Integrable b)
        (forall v z : Real, abs (z - y) < r -> abs (D z v) <= b v)))

theorem mass_deriv {F D : Real -> Profile} {y : Real}
    (hi : forall z, Integrable (F z))
    (hd : forall z v, HasDerivAt (fun w => F w v) (D z v) z)
    (hb : Dominated D y) :
    And (Integrable (D y)) (HasDerivAt (fun z => mass (F z)) (mass (D y)) y) := by
  let r := hb.2.choose
  have hm := hb.1
  have hr : 0 < r := hb.2.choose_spec.1
  let b := hb.2.choose_spec.2.choose
  have hiB : Integrable b := hb.2.choose_spec.2.choose_spec.1
  have hB := hb.2.choose_spec.2.choose_spec.2
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := b) (Metric.ball_mem_nhds y hr)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi y) hm _ hiB
  next =>
    exact Eventually.of_forall fun v z _ => hd z v
  next =>
    apply Eventually.of_forall
    intro v z hz
    rw [Real.norm_eq_abs]
    exact hB v z (by simpa only [Metric.mem_ball, Real.dist_eq] using hz)

structure State where
  theta : Real
  eps : Real
  sigma_s : Real
  E : Real
  x : Real
  t : Real
  rho : Real -> Real -> Real
  g : Real -> Real -> Profile
  G : Profile
  theta_pos : 0 < theta
  eps_pos : 0 < eps
  sigma_s_pos : 0 < sigma_s

namespace State
variable (s : State)
def M := maxwell s.theta
def r := s.rho s.x s.t
def rt := deriv (s.rho s.x) s.t
def rx := deriv (fun y => s.rho y s.t) s.x
def g0 := s.g s.x s.t
def dtg (z v : Real) := deriv (fun w => s.g s.x w v) z
def dxg (z v : Real) := deriv (fun w => s.g w s.t v) z
def dvg := deriv s.g0
def flux (y : Real) := mass (fun v => v * s.g y s.t v)
def transport (v : Real) := v * s.dxg s.x v - s.E * s.dvg v
def f (y z v : Real) := s.rho y z * s.M v + s.eps * s.g y z v
def Q := collision s.theta s.g0

-- No field here assumes the macro equation or the micro equation.
structure Regular : Prop where
  rhoT : DifferentiableAt Real (s.rho s.x) s.t
  rhoX : DifferentiableAt Real (fun y => s.rho y s.t) s.x
  gT : forall z v, DifferentiableAt Real (fun w => s.g s.x w v) z
  gX : forall z v, DifferentiableAt Real (fun w => s.g w s.t v) z
  gV : forall v, DifferentiableAt Real s.g0 v
  intG : Integrable s.G
  intg : forall z, Integrable (s.g s.x z)
  intvg : forall y, Integrable (fun v => v * s.g y s.t v)
  intDv : Integrable s.dvg
  domT : Dominated s.dtg s.t
  domX : Dominated (fun y v => v * s.dxg y v) s.x
  microscopic : forall z, mass (s.g s.x z) = 0

def sbe : Prop := forall v,
  s.eps * deriv (fun z => s.f s.x z v) s.t +
    v * deriv (fun y => s.f y s.t v) s.x - s.E * deriv (s.f s.x s.t) v =
    s.sigma_s / s.eps * collision s.theta (s.f s.x s.t) v + s.eps * s.G v

-- Equation (3.5) before replacing the derivative of M.
def expanded : Prop := forall v,
  s.eps * s.rt * s.M v + s.eps ^ 2 * s.dtg s.t v +
  v * s.rx * s.M v + s.eps * v * s.dxg s.x v -
  s.E * s.r * deriv s.M v - s.eps * s.E * s.dvg v =
  s.sigma_s * s.Q v + s.eps * s.G v

def macroEq : Prop := s.rt + deriv s.flux s.x = mass s.G

def microEq : Prop := forall v,
  s.eps ^ 2 * s.dtg s.t v + s.eps * perp s.theta s.transport v +
  v * s.rx * s.M v + (1 / s.theta) * v * s.E * s.r * s.M v =
  s.sigma_s * s.Q v + s.eps * perp s.theta s.G v

theorem density_f (h : s.Regular) : mass (s.f s.x s.t) = s.r := by
  have hm : Integrable s.M := integrable_M s.theta_pos
  have hg : Integrable s.g0 := h.intg s.t
  change integral volume (fun v => s.r * s.M v + s.eps * s.g0 v) = s.r
  rw [integral_add (hm.const_mul s.r) (hg.const_mul s.eps),
    integral_const_mul, integral_const_mul,
    show integral volume s.M = 1 from mass_M s.theta_pos,
    show integral volume s.g0 = 0 from h.microscopic s.t]
  ring

theorem collision_f (h : s.Regular) (v : Real) :
    collision s.theta (s.f s.x s.t) v = s.eps * s.Q v := by
  change mass (s.f s.x s.t) * s.M v - (s.r * s.M v + s.eps * s.g0 v) =
    s.eps * (mass s.g0 * s.M v - s.g0 v)
  rw [s.density_f h, show mass s.g0 = 0 from h.microscopic s.t]
  ring

-- Both directions are useful when reconstructing f.
theorem eq3_5 (h : s.Regular) : Iff s.sbe s.expanded := by
  apply forall_congr'
  intro v
  have ht : deriv (fun z => s.f s.x z v) s.t = s.rt * s.M v + s.eps * s.dtg s.t v :=
    ((h.rhoT.hasDerivAt.mul_const (s.M v)).add
      ((h.gT s.t v).hasDerivAt.const_mul s.eps)).deriv
  have hx : deriv (fun y => s.f y s.t v) s.x = s.rx * s.M v + s.eps * s.dxg s.x v :=
    ((h.rhoX.hasDerivAt.mul_const (s.M v)).add
      ((h.gX s.x v).hasDerivAt.const_mul s.eps)).deriv
  have hv : deriv (s.f s.x s.t) v = s.r * deriv s.M v + s.eps * s.dvg v :=
    ((((deriv_M s.theta v).differentiableAt.hasDerivAt).const_mul s.r).add
      ((h.gV v).hasDerivAt.const_mul s.eps)).deriv
  have hc : s.sigma_s / s.eps * (s.eps * s.Q v) = s.sigma_s * s.Q v := by
    have he := s.eps_pos
    field_simp
  rw [ht, hx, hv, s.collision_f h, hc]
  apply iff_of_eq
  congr 1
  ring

-- Differentiate the zero mass of g and the flux, with an L1 majorant.
theorem time_mass (h : s.Regular) :
    And (Integrable (s.dtg s.t)) (mass (s.dtg s.t) = 0) := by
  have hh := mass_deriv h.intg (fun z v => (h.gT z v).hasDerivAt) h.domT
  refine And.intro hh.1 ?_
  have hd := hh.2
  rw [show (fun z => mass (s.g s.x z)) = (fun _ => 0) from funext h.microscopic] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem transport_mass (h : s.Regular) :
    And (Integrable s.transport) (mass s.transport = deriv s.flux s.x) := by
  have hh := mass_deriv h.intvg
    (fun y v => (h.gX y v).hasDerivAt.const_mul v) h.domX
  have hz : integral volume s.dvg = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v => (h.gV v).hasDerivAt) h.intDv (h.intg s.t)
  refine And.intro (hh.1.sub (h.intDv.const_mul s.E)) ?_
  unfold mass transport dxg
  rw [integral_sub hh.1 (h.intDv.const_mul s.E), integral_const_mul, hz, mul_zero, sub_zero]
  exact hh.2.deriv.symm

-- Group (3.5) into terms with explicit velocity moments.
def drift := s.rx + s.E * s.r / s.theta

def grouped : Prop := forall v,
    s.eps * s.rt * s.M v + s.eps ^ 2 * s.dtg s.t v +
    s.eps * s.transport v + s.drift * (v * s.M v) =
    s.sigma_s * s.Q v + s.eps * s.G v

theorem regroup : Iff s.expanded s.grouped := by
  apply forall_congr'
  intro v
  rw [show deriv s.M v = -(v/s.theta) * s.M v from (deriv_M s.theta v).deriv]
  unfold transport drift
  apply iff_of_eq
  congr 1
  ring

-- Integrate all terms of (3.5), using actual integrability proofs.
theorem eq3_4 (h : s.Regular) (h35 : s.expanded) : s.macroEq := by
  have ht := s.time_mass h
  have hb := s.transport_mass h
  have hm : Integrable s.M := integrable_M s.theta_pos
  have hv : Integrable (fun v => v * s.M v) := integrable_vM s.theta_pos
  have hg : Integrable s.g0 := h.intg s.t
  have hq : Integrable s.Q := (hm.const_mul (mass s.g0)).sub hg
  have ha := hm.const_mul (s.eps * s.rt)
  have hc := ht.1.const_mul (s.eps ^ 2)
  have hd := hb.1.const_mul s.eps
  have hac : Integrable (fun v => s.eps * s.rt * s.M v + s.eps ^ 2 * s.dtg s.t v) :=
    ha.add hc
  have hacd : Integrable
      (fun v => s.eps * s.rt * s.M v + s.eps ^ 2 * s.dtg s.t v + s.eps * s.transport v) :=
    hac.add hd
  have heq := congrArg (integral volume) (funext (s.regroup.mp h35))
  rw [integral_add hacd (hv.const_mul s.drift), integral_add hac hd, integral_add ha hc,
      integral_add (hq.const_mul s.sigma_s) (h.intG.const_mul s.eps)] at heq
  simp only [integral_const_mul] at heq
  rw [show integral volume s.M = 1 from mass_M s.theta_pos,
      show integral volume (s.dtg s.t) = 0 from ht.2,
      show integral volume s.transport = deriv s.flux s.x from hb.2,
      show integral volume (fun v => v * s.M v) = 0 from mass_vM s.theta,
      show integral volume s.Q = 0 from collision_conserves s.theta_pos hg] at heq
  unfold macroEq mass
  apply sub_eq_zero.mp
  apply (mul_eq_zero_iff_left s.eps_pos.ne').mp
  linarith only [heq]

-- Projecting by I - Pi amounts to subtracting eps * M times (3.4).
theorem eq3_6 (h : s.Regular) :
    Iff s.sbe (And s.macroEq s.microEq) := by
  rw [s.eq3_5 h, s.regroup]
  have htransport := (s.transport_mass h).2
  constructor
  next =>
    intro hg
    have hm := s.eq3_4 h (s.regroup.mpr hg)
    refine And.intro hm ?_
    intro v
    unfold perp project
    rw [htransport]
    change s.rt + deriv s.flux s.x = mass s.G at hm
    have hgv := hg v
    unfold drift at hgv
    change s.eps ^ 2 * s.dtg s.t v +
      s.eps * (s.transport v - deriv s.flux s.x * s.M v) +
      v * s.rx * s.M v + (1 / s.theta) * v * s.E * s.r * s.M v =
      s.sigma_s * s.Q v + s.eps * (s.G v - mass s.G * s.M v)
    linear_combination hgv - s.eps * s.M v * hm
  next =>
    intro hs v
    have hm := hs.1
    have hmi := hs.2 v
    unfold macroEq at hm
    unfold perp project at hmi
    rw [htransport] at hmi
    unfold drift M at *
    linear_combination hmi + s.eps * maxwell s.theta v * hm

end State
end Kinetic

/-! ### 3.2-3.3. Discrete velocity space and the modified Maxwellian -/
namespace Discrete
open Velocity Kinetic

variable {n : Nat} (V : Grid n) {theta : Real}

-- The definitions are valid for any nodal array. Positivity or normalization
-- is stated explicitly when used. In particular, odd moments do not
-- determine a unique distribution.
def innerH (m f g : Values n) : Real :=
  mean V (fun i => f i * g i / m i)
def projH (m f : Values n) : Values n := fun i => mean V f * m i
def microH (m f : Values n) (eps : Real) : Values n :=
  fun i => (f i - projH V m f i) / eps
def moment (m : Values n) (ell : Nat) : Real :=
  mean V (fun i => node V i ^ ell * m i)
def absMoment (m : Values n) : Real :=
  mean V (fun i => abs (node V i) * m i)

structure Assumption3_2 (m : Values n) : Prop where
  mu0 : moment V m 0 = 1
  mu1 : moment V m 1 = 0
  signedSecond : mean V (fun i => node V i * abs (node V i) * m i) = 0

theorem innerH_mass (m f : Values n) (hm : forall i, 0 < m i) :
    innerH V m f m = mean V f := by
  apply congrArg (mean V)
  funext i
  have hp := hm i
  field_simp

theorem mass_of_assumption {m : Values n} (hm : Assumption3_2 V m) : mean V m = 1 := by
  simpa only [moment, pow_zero, one_mul] using hm.mu0

theorem mean_projH {m : Values n} (hm : Assumption3_2 V m) (f : Values n) :
    mean V (projH V m f) = mean V f := by
  unfold projH
  rw [mean_scale, mass_of_assumption V hm, mul_one]

theorem projH_twice {m : Values n} (hm : Assumption3_2 V m) (f : Values n) :
    projH V m (projH V m f) = projH V m f := by
  funext i
  exact congrArg (fun c => c * m i) (mean_projH V hm f)

-- Even at eps = 0 the unscaled remainder has zero mass.
theorem remainder_zero {m : Values n} (hm : Assumption3_2 V m) (f : Values n) :
    mean V (fun i => f i - projH V m f i) = 0 := by
  rw [mean_sub, mean_projH V hm, sub_self]

theorem discrete_split {m : Values n} (hm : Assumption3_2 V m) (f : Values n)
    {eps : Real} (he : 0 < eps) :
    And (forall i, f i = projH V m f i + eps * microH V m f eps i)
        (mean V (microH V m f eps) = 0) := by
  constructor
  next =>
    intro i
    unfold microH
    field_simp
    ring
  next =>
    have hi : microH V m f eps = fun i => (1 / eps) * (f i - projH V m f i) := by
      funext i
      unfold microH
      ring
    rw [hi, mean_scale, remainder_zero V hm, mul_zero]

-- Gaussian samples divided by their quadrature mass.
def normalizer (theta : Real) := mean V (fun i => maxwell theta (node V i))
def modified (theta : Real) : Values n :=
  fun i => maxwell theta (node V i) / normalizer V theta

theorem normalizer_pos (ht : 0 < theta) : 0 < normalizer V theta := by
  unfold normalizer mean
  apply Finset.sum_pos
  next =>
    intro i _
    exact mul_pos (hv_pos V) (maxwell_pos ht _)
  next =>
    exact Finset.univ_nonempty_iff.mpr (Nonempty.intro (Fin.mk 0 V.size_pos))

theorem modified_pos (ht : 0 < theta) (i : Fin n) : 0 < modified V theta i :=
  div_pos (maxwell_pos ht _) (normalizer_pos V ht)

theorem modified_even (theta : Real) (i : Fin n) :
    modified V theta i.rev = modified V theta i := by
  unfold modified
  rw [reflected, maxwell_even]

theorem normalized (ht : 0 < theta) : mean V (modified V theta) = 1 := by
  simpa only [modified, normalizer, mean, Finset.sum_div, mul_div_assoc] using
    div_self (normalizer_pos V ht).ne'

theorem assumption3_2 (ht : 0 < theta) : Assumption3_2 V (modified V theta) := by
  constructor
  next =>
    simpa only [moment, pow_zero, one_mul] using normalized V ht
  next =>
    apply mean_odd
    intro i
    rw [reflected, modified_even]
    ring
  next =>
    apply mean_odd
    intro i
    rw [reflected, modified_even, abs_neg]
    ring

end Discrete

/-! ### 3.3. Square-root ratios (Corollary 3.3) -/
namespace Ratios
open Velocity Kinetic Discrete

variable {n : Nat} (V : Grid n) {theta : Real}

def ratio (theta : Real) (i j : Fin n) : Real :=
  Real.sqrt (modified V theta j) / Real.sqrt (modified V theta i)

def exponent (theta : Real) (i j : Fin n) : Real :=
  -((node V j - node V i) * (node V j + node V i)) / (4 * theta)

-- Both normalization constants cancel. This step uses the sampled Gaussian
-- formula in addition to the three moment conditions of Assumption 3.2.
theorem ratio_formula (ht : 0 < theta) (i j : Fin n) :
    ratio V theta i j = Real.exp (exponent V theta i j) := by
  have hi := modified_pos V ht i
  have hj := modified_pos V ht j
  unfold ratio
  rw [(Real.sqrt_div hj.le (modified V theta i)).symm]
  apply (Real.sqrt_eq_iff_eq_sq (div_nonneg hj.le hi.le) (Real.exp_pos _).le).mpr
  have hd : exponent V theta i j + exponent V theta i j =
      -(1 / (2 * theta)) * node V j ^ 2 - -(1 / (2 * theta)) * node V i ^ 2 := by
    unfold exponent
    ring
  rw [pow_two, (Real.exp_add _ _).symm, hd, Real.exp_sub]
  have hz := normalizer_pos V ht
  have hp := prefactor_pos ht
  unfold modified maxwell
  field_simp

theorem exp_error (x : Real) :
    abs (1 - Real.exp x) <= abs x * Real.exp (abs x) := by
  have h1 : abs x <= abs x * Real.exp (abs x) := by
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr (abs_nonneg _))
  have h2 : (-x + 1) * Real.exp x <= 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rwa [(Real.exp_add _ _).symm, neg_add_cancel, Real.exp_zero] at h
  have h3 : x * Real.exp x <= abs x * Real.exp (abs x) :=
    mul_le_mul (le_abs_self x) (Real.exp_monotone (le_abs_self x))
      (Real.exp_pos _).le (abs_nonneg x)
  rw [abs_le]
  constructor
  next =>
    linarith
  next =>
    linarith [Real.add_one_le_exp x, neg_le_abs x]

def radius (theta : Real) := V.vmax * hv V / (2 * theta)

theorem exponent_bound (ht : 0 < theta) (i j : Fin n) (hij : j.val = i.val + 1) :
    abs (exponent V theta i j) <= radius V theta := by
  have hsum : abs (node V j + node V i) <= 2 * V.vmax :=
    (abs_add_le _ _).trans (by linarith [node_bound V i, node_bound V j])
  unfold exponent radius
  rw [adjacent V i j hij, abs_div, abs_neg, abs_mul, abs_of_pos (hv_pos V),
    abs_of_pos (show 0 < 4 * theta by positivity)]
  have h := mul_le_mul_of_nonneg_left hsum (hv_pos V).le
  field_simp
  linarith

theorem corollary3_3 (ht : 0 < theta)
    (hmesh : hv V <= (2 * theta / V.vmax) * Real.log 2)
    (i j : Fin n) (hij : j.val = i.val + 1) :
    abs (1 - ratio V theta i j) <= V.vmax * hv V / theta := by
  have hv := V.vmax_pos
  have ha := exponent_bound V ht i j hij
  have hb : radius V theta <= Real.log 2 := by
    unfold radius
    field_simp at hmesh
    field_simp
    linarith
  have hc : Real.exp (radius V theta) <= 2 :=
    (Real.exp_monotone hb).trans_eq (Real.exp_log (by norm_num))
  rw [ratio_formula V ht]
  calc
    _ <= abs (exponent V theta i j) * Real.exp (abs (exponent V theta i j)) :=
      exp_error _
    _ <= radius V theta * Real.exp (radius V theta) :=
      mul_le_mul ha (Real.exp_monotone ha) (Real.exp_pos _).le ((abs_nonneg _).trans ha)
    _ <= radius V theta * 2 := mul_le_mul_of_nonneg_left hc ((abs_nonneg _).trans ha)
    _ = _ := by unfold radius; ring

#check corollary3_3
-- The supremum is over interior neighboring pairs only.
abbrev Edge (n : Nat) := {p : Prod (Fin n) (Fin n) // p.2.val = p.1.val + 1}

theorem corollary3_3_sup (ht : 0 < theta) (hn : 2 <= n)
    (hmesh : hv V <= (2 * theta / V.vmax) * Real.log 2) :
    sSup (Set.range fun e : Edge n => abs (1 - ratio V theta e.val.1 e.val.2)) <=
      V.vmax * hv V / theta := by
  have he : Nonempty (Edge n) :=
    Nonempty.intro (Subtype.mk (Fin.mk 0 V.size_pos, Fin.mk 1 hn) rfl)
  apply csSup_le (Set.range_nonempty _)
  intro z hz
  have hz' : Exists fun e : Edge n => abs (1 - ratio V theta e.val.1 e.val.2) = z := hz
  rw [hz'.choose_spec.symm]
  exact corollary3_3 V ht hmesh _ _ hz'.choose.property

end Ratios

/-! ### 3.3. A mesh-uniform proof of Corollary 3.4

The approximation sign in the paper does not give a quantitative bound.
Here is a direct proof on the truncated, normalized midpoint grid. It needs
no asymptotic replacement of a finite sum by an integral.

Write h = hv and M for the continuous Gaussian. At the face x use
    F(x) = x M(x - h/2) for x >= 0, and x M(x + h/2) for x < 0.
The chosen sample is on the side nearer the origin. The face difference
in cell_bound telescopes on summation. The two outer faces have favorable
signs. This gives mu_2 <= 2 theta + h^2/2 on every mesh.
-/
namespace Moments
open Velocity Kinetic Discrete

variable {theta h : Real}

def faceFlux (theta h x : Real) : Real :=
  if 0 <= x then x * maxwell theta (x - h/2) else x * maxwell theta (x + h/2)

theorem faceFlux_odd (theta h x : Real) :
    faceFlux theta h (-x) = -faceFlux theta h x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  next =>
    rw [faceFlux, faceFlux, ite_eq_left (by linarith), ite_eq_right (by linarith),
      show -x - h/2 = -(x + h/2) by ring, maxwell_even, neg_mul]
  next =>
    subst x
    simp [faceFlux]
  next =>
    rw [faceFlux, faceFlux, ite_eq_right (by linarith), ite_eq_left hx.le,
      show -x + h/2 = -(x - h/2) by ring, maxwell_even, neg_mul]

-- exp(y) >= 1 + y, with y = h*x/theta.
theorem gaussian_step (ht : 0 < theta) (h x : Real) :
    (theta + h*x) * maxwell theta (x + h/2) <= theta * maxwell theta (x - h/2) := by
  have heq : maxwell theta (x - h/2) =
      Real.exp (h*x/theta) * maxwell theta (x + h/2) := by
    have hex : -(1 / (2 * theta)) * (x - h/2)^2 =
        h*x/theta + -(1 / (2 * theta)) * (x + h/2)^2 := by ring
    unfold maxwell
    rw [hex, Real.exp_add]
    ring
  have hlin : theta + h*x = theta * (h*x/theta + 1) := by
    field_simp
    ring
  rw [heq, hlin, (mul_assoc theta (Real.exp _) _).symm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ht.le) (maxwell_pos ht _).le

private theorem cell_nonneg (ht : 0 < theta) (hh : 0 < h) {v : Real} (hv : 0 <= v) :
    h * (v^2 * maxwell theta v) +
      2 * theta * (faceFlux theta h (v + h/2) - faceFlux theta h (v - h/2)) <=
    (2 * theta + h^2/2) * (h * maxwell theta v) := by
  have hm := mul_pos hh (maxwell_pos ht v)
  rw [faceFlux, ite_eq_left (by linarith), add_sub_cancel_right, faceFlux]
  by_cases hl : 0 <= v - h/2
  next =>
    rw [ite_eq_left hl]
    have hs := mul_le_mul_of_nonneg_left (gaussian_step ht h (v - h/2)) hl
    rw [sub_add_cancel] at hs
    have hsq := mul_nonneg (sq_nonneg (v - h)) hm.le
    linarith only [hs, hsq]
  next =>
    rw [ite_eq_right hl, sub_add_cancel]
    have hsq : v ^ 2 <= h ^ 2 / 2 := by
      nlinarith [mul_self_le_mul_self hv (show v <= h/2 by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hsq hm.le]

theorem cell_bound (ht : 0 < theta) (hh : 0 < h) (v : Real) :
    h * (v^2 * maxwell theta v) +
      2 * theta * (faceFlux theta h (v + h/2) - faceFlux theta h (v - h/2)) <=
    (2 * theta + h^2/2) * (h * maxwell theta v) := by
  rcases le_total 0 v with hv | hv
  next =>
    exact cell_nonneg ht hh hv
  next =>
    have hn := cell_nonneg ht hh (neg_nonneg.mpr hv)
    rw [neg_sq, maxwell_even, show -v + h/2 = -(v - h/2) by ring,
      show -v - h/2 = -(v + h/2) by ring, faceFlux_odd, faceFlux_odd] at hn
    linarith only [hn]

variable {n : Nat} (V : Grid n)

def faceTerm (theta : Real) (k : Nat) : Real := faceFlux theta (hv V) (face V k)

theorem boundary_nonneg (ht : 0 < theta) :
    0 <= Finset.univ.sum (fun i : Fin n =>
      faceTerm V theta (i.val + 1) - faceTerm V theta i.val) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => faceTerm V theta (k+1) - faceTerm V theta k) n,
    Finset.sum_range_sub]
  unfold faceTerm
  rw [first_face, last_face, faceFlux_odd]
  have hp := V.vmax_pos
  rw [faceFlux, ite_eq_left hp.le]
  linarith [mul_pos hp (maxwell_pos ht (V.vmax - hv V/2))]

theorem raw_second (ht : 0 < theta) :
    mean V (fun i => node V i ^ 2 * maxwell theta (node V i)) <=
      (2 * theta + hv V ^ 2 / 2) * normalizer V theta := by
  let L := fun i : Fin n => hv V * (node V i ^ 2 * maxwell theta (node V i))
  let B := fun i : Fin n => faceTerm V theta (i.val + 1) - faceTerm V theta i.val
  let W := fun i : Fin n => hv V * maxwell theta (node V i)
  let c := 2 * theta + hv V ^ 2 / 2
  have hs : Finset.univ.sum (fun i => L i + 2 * theta * B i) <=
      Finset.univ.sum (fun i => c * W i) := by
    apply Finset.sum_le_sum
    intro i _
    unfold L B W c faceTerm
    rw [(faces V i).1, (faces V i).2]
    exact cell_bound ht (hv_pos V) (node V i)
  rw [Finset.sum_add_distrib, (Finset.mul_sum _ B (2 * theta)).symm,
    (Finset.mul_sum _ W c).symm] at hs
  have hB : 0 <= 2 * theta * Finset.univ.sum B :=
    mul_nonneg (by positivity) (boundary_nonneg V ht)
  exact (le_add_of_nonneg_right hB).trans hs

theorem second_all_meshes (ht : 0 < theta) :
    moment V (modified V theta) 2 <= 2 * theta + hv V ^ 2 / 2 := by
  have hZ := normalizer_pos V ht
  have he : moment V (modified V theta) 2 =
      mean V (fun i => node V i ^ 2 * maxwell theta (node V i)) / normalizer V theta := by
    simp only [moment, modified, mean, Finset.sum_div, mul_div_assoc]
  rw [he]
  have hraw := raw_second V ht
  field_simp
  linarith only [hraw]

-- An explicit choice of constants for the paper. Neither depends on n or vmax.
def hv1 (theta : Real) : Real := Real.sqrt (2 * theta)
def C1 : Real := 3

theorem corollary3_4 (ht : 0 < theta) (hmesh : hv V <= hv1 theta) :
    moment V (modified V theta) 2 <= C1 * theta := by
  have hs := mul_self_le_mul_self (hv_pos V).le hmesh
  unfold hv1 at hs
  rw [Real.mul_self_sqrt (by positivity)] at hs
  unfold C1
  linarith only [hs, second_all_meshes V ht]

/-! ### 3.3. Absolute first moment (Corollary 3.5) -/

-- The Cauchy-Schwarz part holds for every nonnegative nodal array.
theorem weighted_cauchy (m : Values n) (hm : forall i, 0 <= m i) :
    absMoment V m ^ 2 <= mean V m * moment V m 2 := by
  let a := fun i => Real.sqrt (weight V i * m i)
  let b := fun i => a i * abs (node V i)
  have ha (i : Fin n) : a i ^ 2 = weight V i * m i :=
    Real.sq_sqrt (mul_nonneg (hv_pos V).le (hm i))
  have h1 : (Finset.univ.sum fun i => a i * b i) = absMoment V m := by
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rw [(mul_assoc _ _ _).symm, (pow_two _).symm, ha]
    ring
  have h2 : (Finset.univ.sum fun i => a i ^ 2) = mean V m :=
    Finset.sum_congr rfl fun i _ => ha i
  have h3 : (Finset.univ.sum fun i => b i ^ 2) = moment V m 2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rw [mul_pow, ha, sq_abs]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rwa [h1, h2, h3] at h

theorem abs_from_second (m : Values n) (hm : forall i, 0 <= m i)
    (h0 : mean V m = 1) {C : Real} (hc : 0 <= C)
    (h2 : moment V m 2 <= C * theta) :
    abs (absMoment V m) <= Real.sqrt C * Real.sqrt theta := by
  have h := weighted_cauchy V m hm
  rw [h0, one_mul] at h
  rw [(Real.sqrt_mul hc theta).symm]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact h.trans h2

theorem corollary3_5 (ht : 0 < theta) (hmesh : hv V <= hv1 theta) :
    abs (absMoment V (modified V theta)) <= Real.sqrt C1 * Real.sqrt theta :=
  abs_from_second V _ (fun i => (modified_pos V ht i).le) (normalized V ht)
    (by norm_num [C1]) (corollary3_4 V ht hmesh)

end Moments

/-! ### Meaning of the approximation signs in Corollaries 3.4 and 3.5

The finite mesh bounds above require no limiting argument. For consistency
with the integrals on the full real line we now let hv tend to zero AND
vmax tend to infinity at fixed positive temperature. The midpoint error on
the box is bounded by hv times the L1 norm of the derivative. This proof
also covers the absolute value of a differentiable function at its zeros.
-/
namespace Quadrature
open Velocity Kinetic Discrete Filter

variable {n : Nat} (V : Grid n)

def sample (q : Profile) := mean V (fun i => q (node V i))
def box (q : Profile) := intervalIntegral q (-V.vmax) V.vmax volume
def piece (q : Profile) (i : Fin n) :=
  intervalIntegral q (face V i.val) (face V (i.val + 1)) volume

theorem pieces_sum {q : Profile} (hq : Integrable q) :
    Finset.univ.sum (piece V q) = box V q := by
  let I := fun k => intervalIntegral q (face V k) (face V (k + 1)) volume
  change (Finset.univ.sum fun i : Fin n => I i.val) = box V q
  rw [Fin.sum_univ_eq_sum_range I n]
  unfold I box
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := face V) (n := n) (fun _ _ => hq.intervalIntegrable),
    first_face, last_face]

-- Any two points in the cell differ in function value by at most
-- the integral of the absolute derivative over the whole cell.
private theorem oscillation {f d : Profile} (hd : forall x, HasDerivAt f (d x) x)
    (hi : Integrable d) {a b x y : Real}
    (hax : a <= x) (hxy : x <= y) (hyb : y <= b) :
    abs (f y - f x) <= intervalIntegral (fun z => abs (d z)) a b volume := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
    (fun z _ => hd z) hi.intervalIntegrable
  have h : norm (intervalIntegral d x y volume) <=
      intervalIntegral (fun z => norm (d z)) x y volume :=
    intervalIntegral.norm_integral_le_integral_norm
      (f := d) hxy
  simp only [Real.norm_eq_abs, he] at h
  exact h.trans (intervalIntegral.integral_mono_interval hax hxy hyb
    (Eventually.of_forall fun z => abs_nonneg (d z)) hi.abs.intervalIntegrable)

private theorem local_error {f d : Profile} (hd : forall x, HasDerivAt f (d x) x)
    (hi : Integrable d) (hf : Integrable f) (i : Fin n) :
    abs (hv V * abs (f (node V i)) - piece V (fun x => abs (f x)) i) <=
      hv V * piece V (fun x => abs (d x)) i := by
  let a := face V i.val
  let b := face V (i.val + 1)
  have hh := hv_pos V
  have hw : b - a = hv V := by
    unfold a b
    rw [(faces V i).1, (faces V i).2]
    ring
  have hab : a <= b := by linarith
  have hl : a <= node V i := by unfold a; linarith [(faces V i).1]
  have hr : node V i <= b := by unfold b; linarith [(faces V i).2]
  let q := fun x => abs (f (node V i)) - abs (f x)
  have hq : forall x, Membership.mem (Set.uIoc a b) x ->
      norm (q x) <= piece V (fun y => abs (d y)) i := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hxa : a < x := hx.1
    have hxb : x <= b := hx.2
    rw [Real.norm_eq_abs]
    apply (abs_abs_sub_abs_le _ _).trans
    rcases le_total x (node V i) with h | h
    next =>
      exact oscillation hd hi hxa.le h hr
    next =>
      rw [abs_sub_comm]
      exact oscillation hd hi hl h hxb
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const hq
  unfold q at bound
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf.abs.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, hw, abs_of_pos hh, Real.norm_eq_abs,
    mul_comm _ (hv V)] at bound
  exact bound

theorem midpoint_error {f d : Profile} (hd : forall x, HasDerivAt f (d x) x)
    (hi : Integrable d) (hf : Integrable f) :
    abs (sample V (fun x => abs (f x)) - box V (fun x => abs (f x))) <=
      hv V * mass (fun x => abs (d x)) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_error V hd hi hf i)
  have h := (Finset.abs_sum_le_sum_abs _ _).trans hsum
  rw [Finset.sum_sub_distrib, (Finset.mul_sum _ (piece V (fun y => abs (d y))) (hv V)).symm,
    pieces_sum V hf.abs, pieces_sum V hi.abs] at h
  have hb : box V (fun x => abs (d x)) <= mass (fun x => abs (d x)) := by
    unfold box mass
    rw [intervalIntegral.integral_of_le (by linarith [V.vmax_pos])]
    exact setIntegral_le_integral hi.abs (Eventually.of_forall fun x => abs_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left hb (hv_pos V).le)

-- No prescribed relation between the two limits is required.
structure Refinement where
  count : Nat -> Nat
  grid : (k : Nat) -> Grid (count k)
  fine : Tendsto (fun k => hv (grid k)) atTop (nhds 0)
  expanding : Tendsto (fun k => (grid k).vmax) atTop atTop

variable (R : Refinement) {theta : Real}

theorem sample_limit {f d : Profile} (hd : forall x, HasDerivAt f (d x) x)
    (hi : Integrable d) (hf : Integrable f) :
    Tendsto (fun k => sample (R.grid k) (fun x => abs (f x))) atTop
      (nhds (mass (fun x => abs (f x)))) := by
  let q := fun x => abs (f x)
  have he : Tendsto (fun k => sample (R.grid k) q - box (R.grid k) q) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun k => abs_nonneg _) (fun k => midpoint_error (R.grid k) hd hi hf)
    simpa only [zero_mul] using R.fine.mul_const (mass (fun x => abs (d x)))
  have hb : Tendsto (fun k => box (R.grid k) q) atTop (nhds (mass q)) :=
    intervalIntegral_tendsto_integral hf.abs
      (tendsto_neg_atTop_atBot.comp R.expanding) R.expanding
  simpa only [sub_add_cancel, zero_add] using he.add hb

def powerM (theta : Real) (p : Nat) (v : Real) := v ^ p * maxwell theta v

theorem powerM_integrable (ht : 0 < theta) (p : Nat) :
    Integrable (powerM theta p) := by
  have hp : (-1 : Real) < (p : Real) := by
    have hn : (0 : Real) <= (p : Real) := by positivity
    linarith
  have h := (integrable_rpow_mul_exp_neg_mul_sq
    (show 0 < 1 / (2 * theta) by positivity) hp).const_mul (prefactor theta)
  simp only [Real.rpow_natCast] at h
  unfold powerM
  simp only [maxwell, mul_left_comm _ (prefactor theta)]
  exact h

theorem powerM_limit (ht : 0 < theta) (p : Nat) :
    Tendsto (fun k => sample (R.grid k) (fun v => abs (powerM theta p v))) atTop
      (nhds (mass (fun v => abs (powerM theta p v)))) := by
  let d := fun v => (p : Real) * powerM theta (p-1) v - powerM theta (p+1) v / theta
  have hd (v : Real) : HasDerivAt (powerM theta p) (d v) v := by
    apply ((hasDerivAt_pow p v).mul (deriv_M theta v)).congr_deriv
    unfold d powerM
    rw [pow_succ]
    ring
  have hi : Integrable d :=
    ((powerM_integrable ht (p-1)).const_mul (p : Real)).sub
      ((powerM_integrable ht (p+1)).div_const theta)
  exact sample_limit R hd hi (powerM_integrable ht p)

theorem normalizer_limit (ht : 0 < theta) :
    Tendsto (fun k => normalizer (R.grid k) theta) atTop (nhds 1) := by
  have he : (fun v => abs (powerM theta 0 v)) = maxwell theta := by
    funext v
    simp only [powerM, pow_zero, one_mul, abs_of_pos (maxwell_pos ht _)]
  have h := powerM_limit R ht 0
  rw [he, mass_M ht] at h
  exact h

-- The relative correction tends to one even for a varying choice of node.
theorem modified_relative_limit (ht : 0 < theta) (i : (k : Nat) -> Fin (R.count k)) :
    Tendsto (fun k => modified (R.grid k) theta (i k) /
      maxwell theta (node (R.grid k) (i k))) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : Real))).div (normalizer_limit R ht) one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro k
  rw [Pi.div_apply]
  unfold modified
  have hp := maxwell_pos ht (node (R.grid k) (i k))
  have hz := normalizer_pos (R.grid k) ht
  field_simp

theorem second_limit (ht : 0 < theta) :
    Tendsto (fun k => moment (R.grid k) (modified (R.grid k) theta) 2)
      atTop (nhds theta) := by
  have he : (fun v => abs (powerM theta 2 v)) = (fun v => v ^ 2 * maxwell theta v) := by
    funext v
    exact abs_of_nonneg (mul_nonneg (sq_nonneg v) (maxwell_pos ht v).le)
  have h := (powerM_limit R ht 2).div (normalizer_limit R ht) one_ne_zero
  rw [he, continuous_second ht, div_one] at h
  simpa only [Pi.div_def, moment, modified, sample, normalizer, mean, Finset.sum_div,
    mul_div_assoc] using h

theorem abs_limit (ht : 0 < theta) :
    Tendsto (fun k => absMoment (R.grid k) (modified (R.grid k) theta))
      atTop (nhds (Real.sqrt (2 * theta / Real.pi))) := by
  have he : (fun v => abs (powerM theta 1 v)) =
      (fun v => abs v * maxwell theta v) := by
    funext v
    simp only [powerM, pow_one, abs_mul, abs_of_pos (maxwell_pos ht _)]
  have h := (powerM_limit R ht 1).div (normalizer_limit R ht) one_ne_zero
  rw [he, continuous_abs ht, div_one] at h
  simpa only [Pi.div_def, absMoment, modified, sample, normalizer, mean, Finset.sum_div,
    mul_div_assoc] using h

end Quadrature

end SBE.Section3
end
