import SBE.SBE_5_lemma

/-!
# Proposition 5.8 - stability of IMEX1-DG1-FD1-P

DG1 uses one constant per spatial cell. Velocity indices run from 0 to m.
The weak equations below allow both alternating spatial fluxes. The FD operator
uses the m interior faces only, so the two exterior numerical fluxes are zero.

Assumption (5) of Proposition 5.8 also sets the first and last velocity
midpoint values of g to zero in every cell at every time level. ZeroEnds
encodes this assumption. It cancels the endpoint difference in (5.20)-(5.23).
The separate growth_with_boundary estimate allows nonzero endpoint values.
-/

noncomputable section
set_option autoImplicit false

namespace SBE.Section5.P58
open SBE.Section5.Parameters

/-! ### The two time step regimes in (5.10) and (5.12) -/

def mu : Real := 1 / 5

structure Params where
  eps : Real
  sigma_s : Real
  theta : Real
  vmax : Real
  B : Real
  Cinv : Real
  hx : Real
  hv : Real
  dt : Real
  C1 : Real

namespace Params

structure Valid (p : Params) : Prop where
  eps : 0 <= p.eps
  sigma_s : 0 < p.sigma_s
  theta : 0 < p.theta
  vmax : 0 < p.vmax
  B : 0 <= p.B
  Cinv : 0 < p.Cinv
  hx : 0 < p.hx
  hv : 0 < p.hv
  dt : 0 < p.dt
  C1 : 0 < p.C1
  mesh : p.hv <= p.theta / (2 * p.vmax)

def small (p : Params) : Prop := p.eps * p.B <= lambdaB p.sigma_s p.theta p.vmax

instance (p : Params) : Decidable p.small := by unfold small; infer_instance

def rate (p : Params) : Real :=
  if p.small then K1 mu p.sigma_s p.theta p.vmax p.B p.C1
  else K2 mu p.eps p.sigma_s p.theta p.vmax p.B p.C1

/-- The four small-field rows and two large-field rows are simultaneous
implications. The product form of the growth restriction covers B = 0. -/
structure CFL (p : Params) : Prop where
  growth : p.dt * p.rate <= 1 / 2
  x : lambdaX mu p.vmax p.Cinv < p.eps / (p.sigma_s * p.hx) ->
    p.dt <= tauX mu p.eps p.sigma_s p.vmax p.Cinv p.hx
  v1 : p.small -> lambdaV mu < p.eps * p.B / (p.sigma_s * p.hv) ->
    p.dt <= tau1V mu p.eps p.sigma_s p.B p.hv
  v2 : Not p.small -> p.dt <= tau2V mu p.eps p.sigma_s p.theta p.vmax p.B p.hv

variable {p : Params}

theorem thresholds (p : Params) :
    And (lambda1B mu p.sigma_s p.theta p.vmax = lambdaB p.sigma_s p.theta p.vmax)
        (lambda2B mu p.sigma_s p.theta p.vmax = lambdaB p.sigma_s p.theta p.vmax) := by
  unfold lambda1B lambda2B lambdaB mu
  constructor <;> ring

private def allowance (p : Params) := p.eps ^ 2 / (2 * p.dt) + (1 - mu) * p.sigma_s / 4

-- If the denominator is nonpositive the coefficient bound is automatic.
private theorem clear_threshold {d A T : Real} (hd : 0 < d) (hT : 0 <= T)
    (ht : 0 < A -> d <= T / A) : d * A <= T := by
  rcases lt_or_ge 0 A with ha | ha
  next =>
    exact (le_div_iff_of_pos ha).mp (ht ha)
  next =>
    exact (mul_nonpos_of_nonneg_of_nonpos hd.le ha).trans hT

private theorem x_control (h : p.Valid) (hc : p.CFL) :
    p.eps * (p.Cinv * p.vmax / p.hx) <= p.allowance / 3 := by
  have hx := h.hx
  have ht := h.dt
  have H : p.dt * (12 * p.eps * p.vmax * p.Cinv - (1 - mu) * p.sigma_s * p.hx)
      <= 2 * p.eps ^ 2 * p.hx := by
    apply clear_threshold ht (by positivity)
    intro ha
    apply hc.x
    have hv := h.vmax
    have hC := h.Cinv
    unfold lambdaX
    have hs := h.sigma_s
    field_simp
    linarith only [ha]
  unfold allowance
  field_simp
  linarith only [H]

private theorem v1_control (h : p.Valid) (hc : p.CFL) (hs : p.small) :
    p.eps * (p.B / (2 * p.hv)) <= p.allowance / 3 := by
  have hv := h.hv
  have ht := h.dt
  have H : p.dt * (6 * p.eps * p.B - (1 - mu) * p.sigma_s * p.hv)
      <= 2 * p.eps ^ 2 * p.hv := by
    apply clear_threshold ht (by positivity)
    intro ha
    apply hc.v1 hs
    unfold lambdaV
    have h_sigma_s := h.sigma_s
    field_simp
    linarith only [ha]
  unfold allowance
  field_simp
  linarith only [H]

private theorem v2_control (h : p.Valid) (hc : p.CFL) (hs : Not p.small) :
    p.eps * (p.B / (2 * p.hv) + p.B * p.vmax / p.theta) <= 2 * p.allowance / 3 := by
  have hv := h.hv
  have ht := h.dt
  have h_theta := h.theta
  have hm := h.vmax
  have hden : 0 < 3 * p.eps * p.theta * p.B +
      (6 * p.eps * p.B * p.vmax - (1 - mu) * p.sigma_s * p.theta) * p.hv := by
    have hmesh := (le_div_iff_of_pos (by positivity : 0 < 2 * p.vmax)).mp h.mesh
    have hlarge := not_le.mp hs
    unfold lambdaB at hlarge
    field_simp at hlarge
    unfold mu
    linarith only [mul_le_mul_of_nonneg_left hmesh (mul_nonneg h.eps h.B),
      mul_lt_mul_of_pos_right hlarge hv]
  have H := (le_div_iff_of_pos hden).mp (hc.v2 hs)
  unfold allowance
  field_simp
  linarith only [H]

private theorem small_bound (h : p.Valid) (hs : p.small) :
    p.eps * (p.B * p.vmax / p.theta) <= p.sigma_s / 15 := by
  have hv := h.vmax
  have ht := h.theta
  have H := (le_div_iff_of_pos (by positivity : 0 < 15 * p.vmax)).mp hs
  field_simp
  linarith only [H]

private theorem transport_control (h : p.Valid) (hc : p.CFL) :
    p.eps * (p.Cinv * p.vmax / p.hx + (p.B / (2 * p.hv) + p.B * p.vmax / p.theta)) <=
      p.allowance := by
  have hx := x_control h hc
  by_cases hs : p.small
  next =>
    have hb : p.sigma_s / 15 <= p.allowance / 3 := by
      have ht := h.dt
      unfold allowance mu
      linarith only [show 0 <= p.eps ^ 2 / (2 * p.dt) by positivity]
    linarith only [hx, v1_control h hc hs, small_bound h hs, hb]
  next =>
    linarith only [hx, v2_control h hc hs]

theorem rate_nonneg (h : p.Valid) : 0 <= p.rate := by
  have he := h.eps
  have hB := h.B
  have hm := h.vmax
  have ht := h.theta
  have hs := h.sigma_s
  unfold rate K1 K2 mu
  split
  next =>
    positivity
  next =>
    exact (show 0 <= Real.sqrt p.C1 * p.B / (2 * p.eps * Real.sqrt p.theta) by
      positivity).trans (le_max_left _ _)

-- Young's parameter for the electric coupling. When B vanishes the
-- coupling is zero, so a positive value can be chosen without division by B.
private theorem young_control (h : p.Valid) :
    Exists fun a : Real => And (0 < a) <|
      And (Real.sqrt p.C1 * a * p.B / Real.sqrt p.theta <= p.rate / 2)
        (p.B * p.vmax / (4 * p.theta * a) + p.eps * (2 * p.B * p.vmax / p.theta) -
          mu * p.sigma_s <= p.rate / 2 * p.eps ^ 2) := by
  have hm := h.vmax
  have ht := h.theta
  have h_sigma_s := h.sigma_s
  have h_mu : 0 < mu := by norm_num [mu]
  have hr := rate_nonneg h
  by_cases hs : p.small
  next =>
    rcases h.B.eq_or_lt with hz | hB
    next =>
      refine Exists.intro 1 (And.intro zero_lt_one (And.intro ?_ ?_))
      next =>
        simp only [<- hz, mul_zero, zero_div]
        positivity
      next =>
        simp only [<- hz, mul_zero, zero_mul, zero_div, add_zero, zero_sub]
        exact (neg_nonpos.mpr (mul_pos h_mu h_sigma_s).le).trans (by positivity)
    next =>
      let a := 3 * p.B * p.vmax / (4 * p.theta * mu * p.sigma_s)
      refine Exists.intro a (And.intro (by unfold a; positivity) (And.intro ?_ ?_))
      next =>
        rw [rate, ite_eq_left hs]
        unfold a K1
        exact le_of_eq (by ring)
      next =>
        have ha : p.B * p.vmax / (4 * p.theta * a) = mu * p.sigma_s / 3 := by
          unfold a
          field_simp
        rw [ha]
        apply le_trans _ (show 0 <= p.rate / 2 * p.eps ^ 2 by positivity)
        unfold mu
        rw [show 2 * p.B * p.vmax / p.theta = 2 * (p.B * p.vmax / p.theta) by ring]
        linarith only [small_bound h hs]
  next =>
    have hl : 0 < p.eps * p.B :=
      lt_trans (show 0 < lambdaB p.sigma_s p.theta p.vmax by unfold lambdaB; positivity)
        (not_le.mp hs)
    have he := pos_of_mul_pos_left hl h.B
    have hg : (6 * p.eps * p.B * p.vmax - 2 * mu * p.sigma_s * p.theta) /
        (p.eps ^ 2 * p.theta) <= p.rate := by
      rw [rate, ite_eq_right hs]
      exact le_max_right _ _
    have hd : Real.sqrt p.C1 * p.B / (2 * p.eps * Real.sqrt p.theta) <= p.rate := by
      rw [rate, ite_eq_right hs]
      exact le_max_left _ _
    refine Exists.intro (1 / (4 * p.eps)) (And.intro (by positivity) (And.intro ?_ ?_))
    next =>
      apply le_trans _ (div_le_div_of_nonneg_right hd (by norm_num : (0 : Real) <= 2))
      exact le_of_eq (by ring)
    next =>
      have hq := (div_le_iff_of_pos (by positivity : 0 < p.eps ^ 2 * p.theta)).mp hg
      field_simp
      linarith only [hq]

/-- Joint coefficient bounds for the transport and electric coupling terms. -/
theorem control (h : p.Valid) (hc : p.CFL) :
    And (0 <= p.rate) <| And (p.dt * p.rate <= 1 / 2) <|
    And (p.eps * (p.Cinv * p.vmax / p.hx + (p.B / (2 * p.hv) + p.B * p.vmax / p.theta)) <=
      p.eps ^ 2 / (2 * p.dt) + (1 - mu) * p.sigma_s / 4) <|
    Exists fun a : Real => And (0 < a) <|
      And (Real.sqrt p.C1 * a * p.B / Real.sqrt p.theta <= p.rate / 2)
        (p.B * p.vmax / (4 * p.theta * a) + p.eps * (2 * p.B * p.vmax / p.theta) -
          mu * p.sigma_s <= p.rate / 2 * p.eps ^ 2) :=
  And.intro (rate_nonneg h) <| And.intro hc.growth <|
    And.intro (transport_control h hc) (young_control h)

end Params
end SBE.Section5.P58

namespace SBE.Section5.P58.Space
open SBE.Section3.Spatial SBE.Section3.Velocity SBE.Section3.Discrete

/-! ### Periodic upwind transport and electric coupling, (5.17)-(5.19) -/

variable {nx nv : Nat} (X : Mesh nx) (V : Grid nv) (M : Values nv)

def sq (g : Fin nx -> Values nv) : Real :=
  Finset.univ.sum fun i => width X i * innerH V M (g i) (g i)

def rhoSq (rho : Fin nx -> Real) : Real :=
  Finset.univ.sum fun i => width X i * (rho i) ^ 2

theorem inner_nonneg (g : Values nv) (hM : forall j, 0 < M j) :
    0 <= innerH V M g g := by
  unfold innerH mean weight
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hv_pos V).le (div_nonneg (mul_self_nonneg (g j)) (hM j).le)

theorem micro_nonneg (g : Fin nx -> Values nv) (hM : forall j, 0 < M j) :
    0 <= sq X V M g :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (X.hx_pos.le.trans (X.lower i)) (inner_nonneg V M (g i) hM)

theorem rhoSq_nonneg (rho : Fin nx -> Real) : 0 <= rhoSq X rho :=
  Finset.sum_nonneg fun i _ => mul_nonneg (X.hx_pos.le.trans (X.lower i)) (sq_nonneg _)

-- Each periodic face is indexed by its left cell. DG1 has zero volume derivative.
def flux (v L R : Real) : Real := if 0 <= v then v * L else v * R

def upwind (f g : Fin nx -> Values nv) : Real :=
  Finset.univ.sum fun i => Finset.univ.sum fun j => weight V j / M j *
    (flux (node V j) (f i j) (f (finRotate nx i) j) * (g i j - g (finRotate nx i) j))

def coupling (theta : Real) (E rho : Fin nx -> Real) (g : Fin nx -> Values nv) : Real :=
  Finset.univ.sum fun i => width X i *
    Finset.univ.sum fun j => weight V j * node V j / theta * E i * rho i * g i j

theorem flux_average (v L R : Real) :
    flux v L R = v * ((L + R) / 2) + abs v / 2 * (L - R) := by
  unfold flux
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_nonpos (le_of_not_ge h)]; ring

theorem upwind_self (g : Fin nx -> Values nv) :
    upwind V M g g = Finset.univ.sum fun i => Finset.univ.sum fun j => weight V j / M j *
      (abs (node V j) / 2 * (g i j - g (finRotate nx i) j) ^ 2) := by
  let d (i : Fin nx) (j : Fin nv) := weight V j / M j * (node V j / 2 * g i j ^ 2)
  have hr : (Finset.univ.sum fun i => Finset.univ.sum (d (finRotate nx i))) =
      Finset.univ.sum (fun i => Finset.univ.sum (d i)) :=
    Equiv.sum_comp (finRotate nx) (fun i => Finset.univ.sum fun j => d i j)
  calc
    _ = Finset.univ.sum fun i => Finset.univ.sum fun j =>
        (d i j - d (finRotate nx i) j + weight V j / M j *
          (abs (node V j) / 2 * (g i j - g (finRotate nx i) j) ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [d]
      rw [flux_average]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hr, sub_self, zero_add]

-- Complete the square directly. The signed difference of new-time squares
-- telescopes after summing over the periodic mesh.
private theorem face_lower {v A B : Real} (L R l r : Real) (ha : abs v <= A) (hb : abs v <= B) :
    -(A / 2) * (L - l) ^ 2 - B / 2 * (R - r) ^ 2 + (v / 2 * l ^ 2 - v / 2 * r ^ 2) <=
      flux v L R * (l - r) := by
  have hL := mul_le_mul_of_nonneg_right ha (sq_nonneg (L - l))
  have hR := mul_le_mul_of_nonneg_right hb (sq_nonneg (R - r))
  unfold flux
  split
  next hv =>
    rw [abs_of_nonneg hv] at hL
    linarith only [hL, mul_nonneg ((abs_nonneg v).trans hb) (sq_nonneg (R - r)),
      mul_nonneg hv (sq_nonneg (L - r))]
  next hv =>
    have hv' := le_of_not_ge hv
    rw [abs_of_nonpos hv'] at hR
    linarith only [hR, mul_nonneg ((abs_nonneg v).trans ha) (sq_nonneg (L - l)),
      mul_nonneg (neg_nonneg.mpr hv') (sq_nonneg (R - l))]

theorem upwind_lower (f g : Fin nx -> Values nv) {Cinv : Real} (hC : 1 <= Cinv)
    (hM : forall j, 0 < M j) :
    -(Cinv * V.vmax / X.hx) * sq X V M (f - g) <= upwind V M f g := by
  let K := Cinv * V.vmax / X.hx
  have hK (i : Fin nx) (j : Fin nv) : abs (node V j) <= K * width X i := by
    calc
      _ <= V.vmax := node_bound V j
      _ <= Cinv * V.vmax := le_mul_of_one_le_left V.vmax_pos.le hC
      _ = K * X.hx := by
        have hx := X.hx_pos
        unfold K
        field_simp
      _ <= _ := mul_le_mul_of_nonneg_left (X.lower i)
        (div_nonneg (mul_nonneg (zero_le_one.trans hC) V.vmax_pos.le) X.hx_pos.le)
  let c (i : Fin nx) (j : Fin nv) :=
    width X i * (weight V j * ((f i j - g i j) * (f i j - g i j) / M j))
  let d (i : Fin nx) (j : Fin nv) := weight V j / M j * (node V j / 2 * g i j ^ 2)
  have hc : (Finset.univ.sum fun i => Finset.univ.sum fun j => c i j) = sq X V M (f - g) := by
    simp only [c, sq, innerH, mean, Finset.mul_sum, Pi.sub_apply]
  have hr (F : Fin nx -> Fin nv -> Real) :
      (Finset.univ.sum fun i => Finset.univ.sum (F (finRotate nx i))) =
        Finset.univ.sum (fun i => Finset.univ.sum (F i)) :=
    Equiv.sum_comp (finRotate nx) (fun i => Finset.univ.sum fun j => F i j)
  calc
    _ = Finset.univ.sum fun i => Finset.univ.sum fun j =>
        (-(K / 2) * c i j - K / 2 * c (finRotate nx i) j +
          (d i j - d (finRotate nx i) j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, <- Finset.mul_sum]
      rw [hr c, hr d, hc]
      dsimp [K]
      ring
    _ <= _ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_left
        (face_lower (f i j) (f (finRotate nx i) j) (g i j) (g (finRotate nx i) j)
          (hK i j) (hK (finRotate nx i) j))
        (show 0 <= weight V j / M j from div_nonneg (hv_pos V).le (hM j).le)
      apply le_trans _ h
      dsimp only [c, d]
      exact le_of_eq (by ring)

private theorem field_upper {a theta B E vmax v m w : Real} (rho g : Real)
    (ha : 0 < a) (h_theta : 0 < theta) (hB : 0 <= B) (hE : abs E <= B)
    (hm : 0 < m) (hw : 0 <= w) (hv : abs v <= vmax) :
    -(w * v / theta * E * rho * g) <=
      (a * B / theta * rho ^ 2) * (w * (abs v * m)) +
        (B * vmax / (4 * theta * a)) * (w * (g * g / m)) := by
  calc
    _ <= abs (w * v / theta * E * rho * g) := neg_le_abs _
    _ = w * abs v / theta * abs E * (abs rho * abs g) := by
      simp only [abs_mul, abs_div, abs_of_nonneg hw, abs_of_pos h_theta, mul_assoc]
    _ <= w * abs v / theta * B * (a * m * abs rho ^ 2 + abs g ^ 2 / (4 * (a * m))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
        (young (abs rho) (abs g) (mul_pos ha hm)) (by positivity) (by positivity)
    _ = (a * B / theta * rho ^ 2) * (w * (abs v * m)) +
        (B * abs v / (4 * theta * a)) * (w * (g * g / m)) := by
      rw [sq_abs, sq_abs]
      ring
    _ <= _ := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hB) (by positivity))
        (mul_nonneg hw (div_nonneg (mul_self_nonneg _) hm.le))

theorem coupling_lower {theta a B C1 : Real} (E rho : Fin nx -> Real) (g : Fin nx -> Values nv)
    (ha : 0 < a) (h_theta : 0 < theta) (hB : 0 <= B)
    (hE : forall i, abs (E i) <= B) (hM : forall j, 0 < M j)
    (hm : absMoment V M <= Real.sqrt C1 * Real.sqrt theta) :
    -(Real.sqrt C1 * a * B / Real.sqrt theta) * rhoSq X rho -
      (B * V.vmax / (4 * theta * a)) * sq X V M g <= coupling X V theta E rho g := by
  have hc (i : Fin nx) :
      -(Finset.univ.sum fun j => weight V j * node V j / theta * E i * rho i * g i j) <=
        (Real.sqrt C1 * a * B / Real.sqrt theta) * rho i ^ 2 +
          (B * V.vmax / (4 * theta * a)) * innerH V M (g i) (g i) := by
    calc
      _ <= (a * B / theta * rho i ^ 2) * absMoment V M +
            (B * V.vmax / (4 * theta * a)) * innerH V M (g i) (g i) := by
        unfold absMoment innerH mean
        rw [<- Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ =>
          field_upper (rho i) (g i j) ha h_theta hB (hE i) (hM j) (hv_pos V).le (node_bound V j)
      _ <= _ := by
        apply add_le_add _ le_rfl
        apply (mul_le_mul_of_nonneg_left hm
          (show 0 <= a * B / theta * rho i ^ 2 by positivity)).trans_eq
        have hs := Real.sqrt_pos_of_pos h_theta
        field_simp
        rw [Real.sq_sqrt h_theta.le]
        ring
  unfold rhoSq sq coupling
  rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (hc i)
    (show 0 <= width X i from X.hx_pos.le.trans (X.lower i))
  linarith only [h]

end SBE.Section5.P58.Space

namespace SBE.Section5.P58.FD
open SBE.Section3.Velocity SBE.Section3.Discrete SBE.Section3.Ratios

/-! ### Velocity summation by parts for Gamma_1 and Gamma_2, (5.20)-(5.23) -/

variable {m : Nat}

/-- The two exterior numerical fluxes vanish. In the interior weight_j = hv
cancels the denominator of the FD difference. -/
def force (M f g : Values (m + 1)) (bp bm : Real) : Real :=
  Finset.univ.sum fun k : Fin m => (bp * f k.succ - bm * f k.castSucc) *
    (g k.succ / M k.succ - g k.castSucc / M k.castSucc)

/-- Summation by parts with a face flux J = -E g_hat. After testing by g/M the
exterior terms vanish by the two flux conditions, with no endpoint assumption on g. -/
theorem difference_form (V : Grid (m + 1)) (M f g : Values (m + 1)) (bp bm : Real)
    (J : Fin (m + 1 + 1) -> Real) (left : J 0 = 0) (right : J (Fin.last (m + 1)) = 0)
    (interior : forall k : Fin m, J k.succ.castSucc = bm * f k.castSucc - bp * f k.succ) :
    (Finset.univ.sum fun j => weight V j * (Micro.acceleration V J j * (g j / M j))) =
      force M f g bp bm := by
  have h_0 : J (0 : Fin (m + 1)).castSucc = 0 := left
  have h_1 : J (Fin.last m).succ = 0 := right
  have hi (k : Fin m) : J k.castSucc.succ = bm * f k.castSucc - bp * f k.succ := interior k
  simp only [weight, Micro.acceleration, <- mul_assoc, mul_div_cancel_real _ (hv_pos V).ne',
    sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j : Fin (m + 1) => J j.succ * (g j / M j)),
    Fin.sum_univ_succ (fun j : Fin (m + 1) => J j.castSucc * (g j / M j)),
    h_0, h_1, zero_mul, zero_mul, add_zero, zero_add, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hi, interior]
  ring

/-- The two summands in the paper account for Gamma_1 and Gamma_2 respectively.
Their combination is estimated at each directed edge below. -/
theorem gamma_split (M f g : Values (m + 1)) (bp bm : Real) :
    force M f g bp bm = force M (f - g) g bp bm + force M g g bp bm := by
  unfold force
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.sub_apply]
  ring

/-- Signed endpoint term. The first and last midpoints lie strictly inside
the velocity interval, even when both exterior fluxes vanish. -/
def boundary (M g : Values (m + 1)) (bp bm : Real) : Real :=
  (bp - bm) * ((g 0 / Real.sqrt (M 0)) ^ 2 -
    (g (Fin.last m) / Real.sqrt (M (Fin.last m))) ^ 2)

private def q (M g : Values (m + 1)) (j : Fin (m + 1)) : Real := (g j / Real.sqrt (M j)) ^ 2

private def lowerEdge (delta u v w : Real) : Real :=
  (u - v) / 2 - w / 2 - delta * (u / 2 + v + w / 2)

-- On an oriented face let x = H_s, y = H_d and z = R_s. The Maxwellian
-- ratio r has the same error bound for both upwind directions.
private theorem ratio_error {r delta : Real} (hr : abs (1 - r) <= delta) (a b : Real) :
    -(delta * (a ^ 2 + b ^ 2) / 2) <= (1 - r) * (a * b) := by
  have hab : abs (a * b) <= (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  have he := (neg_le_abs ((1 - r) * (a * b))).trans
    ((abs_mul _ _).le.trans (mul_le_mul hr hab (abs_nonneg _) ((abs_nonneg _).trans hr)))
  linarith only [he]

-- (5.20) Young's inequality for Gamma_1 with theta_4 = 1/2.
private theorem gamma_1_edge {r delta : Real} (hr : abs (1 - r) <= delta) (x y z : Real) :
    -(x - y) ^ 2 / 2 - z ^ 2 / 2 - delta * (z ^ 2 + y ^ 2) / 2 <= z * (x - r * y) := by
  linarith only [ratio_error hr z y, sq_nonneg (x - y + z)]

-- (5.21) Gamma_2 supplies the opposite jump square. The difference x^2 - y^2
-- telescopes to the outermost midpoint values in directed_bound.
private theorem gamma_2_edge {r delta : Real} (hr : abs (1 - r) <= delta) (x y : Real) :
    (x - y) ^ 2 / 2 + (x ^ 2 - y ^ 2) / 2 - delta * (x ^ 2 + y ^ 2) / 2 <=
      x * (x - r * y) := by
  linarith only [ratio_error hr x y]

private theorem edge_young {r delta : Real} (hr : abs (1 - r) <= delta) (x y z : Real) :
    lowerEdge delta (x ^ 2) (y ^ 2) (z ^ 2) <= (x + z) * (x - r * y) := by
  unfold lowerEdge
  linarith only [gamma_1_edge hr x y z, gamma_2_edge hr x y]

private theorem directed_edge (M f g : Values (m + 1)) (s d : Fin (m + 1))
    (hM : forall i, 0 < M i) {delta : Real}
    (hr : abs (1 - Real.sqrt (M s) / Real.sqrt (M d)) <= delta) :
    lowerEdge delta (q M g s) (q M g d) (q M (f - g) s) <=
      f s * (g s / M s - g d / M d) := by
  refine (edge_young hr (g s / Real.sqrt (M s)) (g d / Real.sqrt (M d))
    ((f - g) s / Real.sqrt (M s))).trans_eq ?_
  have hms := hM s
  have hmd := hM d
  have hs := Real.sqrt_pos.mpr (hM s)
  have hd := Real.sqrt_pos.mpr (hM d)
  rw [Pi.sub_apply]
  field_simp
  rw [Real.sq_sqrt (hM s).le, Real.sq_sqrt (hM d).le]
  ring

private def loss (delta : Real) (M f g : Values (m + 1)) : Real :=
  (1 / 2 + delta) * Finset.univ.sum (q M (f - g)) +
    (3 / 2 * delta) * Finset.univ.sum (q M g)

private def directed (M f g : Values (m + 1)) (s d : Fin m -> Fin (m + 1)) : Real :=
  Finset.univ.sum fun k => f (s k) * (g (s k) / M (s k) - g (d k) / M (d k))

-- The two index maps omit s_0 and d_0 respectively. The difference of
-- neighboring squares telescopes, retaining both endpoints with their signs.
private theorem directed_bound (M f g : Values (m + 1)) (hM : forall i, 0 < M i)
    (s d : Fin m -> Fin (m + 1)) (s_0 d_0 : Fin (m + 1))
    (hs : forall F : Values (m + 1), (Finset.univ.sum fun k => F (s k)) = Finset.univ.sum F - F s_0)
    (hd : forall F : Values (m + 1), (Finset.univ.sum fun k => F (d k)) = Finset.univ.sum F - F d_0)
    {delta : Real} (h_delta : 0 <= delta)
    (hr : forall k, abs (1 - Real.sqrt (M (s k)) / Real.sqrt (M (d k))) <= delta) :
    (q M g d_0 - q M g s_0) / 2 - loss delta M f g <= directed M f g s d := by
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    fun k _ => directed_edge M f g (s k) (d k) hM (hr k))
  simp only [lowerEdge, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    <- Finset.sum_div, <- Finset.mul_sum, hs, hd]
  have hu : 0 <= q M g s_0 := sq_nonneg _
  have hv : 0 <= q M g d_0 := sq_nonneg _
  have hw : 0 <= q M (f - g) s_0 := sq_nonneg _
  have hsum : 0 <= Finset.univ.sum (q M (f - g)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold loss
  linarith only [hw, mul_nonneg h_delta hu, mul_nonneg h_delta hv,
    mul_nonneg h_delta hw, mul_nonneg h_delta hsum]

private theorem weighted_bound (M f g : Values (m + 1)) (hM : forall i, 0 < M i)
    {delta bp bm B : Real} (h_delta : 0 <= delta) (hp : 0 <= bp) (hm : 0 <= bm) (hB : bp + bm <= B)
    (hforward : forall k : Fin m,
      abs (1 - Real.sqrt (M k.succ) / Real.sqrt (M k.castSucc)) <= delta)
    (hbackward : forall k : Fin m,
      abs (1 - Real.sqrt (M k.castSucc) / Real.sqrt (M k.succ)) <= delta) :
    -(B * loss delta M f g) - boundary M g bp bm / 2 <= force M f g bp bm := by
  have hs (F : Values (m + 1)) :
      (Finset.univ.sum fun k : Fin m => F k.succ) = Finset.univ.sum F - F 0 := by
    linarith only [Fin.sum_univ_succ F]
  have hd (F : Values (m + 1)) :
      (Finset.univ.sum fun k : Fin m => F k.castSucc) = Finset.univ.sum F - F (Fin.last m) := by
    linarith only [Fin.sum_univ_castSucc F]
  have h_1 := directed_bound M f g hM Fin.succ Fin.castSucc 0 (Fin.last m) hs hd h_delta hforward
  have h_2 := directed_bound M f g hM Fin.castSucc Fin.succ (Fin.last m) 0 hd hs h_delta hbackward
  have hnonneg : 0 <= loss delta M f g := by
    unfold loss q
    positivity
  have split : force M f g bp bm = bp * directed M f g Fin.succ Fin.castSucc +
      bm * directed M f g Fin.castSucc Fin.succ := by
    unfold force directed
    rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [split]
  change -(B * loss delta M f g) - (bp - bm) * (q M g 0 - q M g (Fin.last m)) / 2 <= _
  linarith only [mul_le_mul_of_nonneg_left h_1 hp, mul_le_mul_of_nonneg_left h_2 hm,
    mul_le_mul_of_nonneg_right hB hnonneg]

private theorem inner_eq_sum (V : Grid (m + 1)) (M g : Values (m + 1)) (hM : forall i, 0 < M i) :
    innerH V M g g = hv V * Finset.univ.sum fun j => q M g j := by
  unfold innerH mean weight q
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow, Real.sq_sqrt (hM i).le, pow_two]

/-- Combined Gamma_1 and Gamma_2 estimate for theta_4 = 1/2, valid for both upwind directions.
The last term is signed, so one may also control it after spatial summation. -/
theorem force_lower_with_boundary (V : Grid (m + 1)) {theta : Real} (ht : 0 < theta)
    (hmesh : hv V <= (2 * theta / V.vmax) * Real.log 2) (f g : Values (m + 1))
    {bp bm B : Real} (hp : 0 <= bp) (hm : 0 <= bm) (hB : bp + bm <= B) :
    -(B / (2 * hv V) + B * V.vmax / theta) * innerH V (modified V theta) (f - g) (f - g) -
      (2 * B * V.vmax / theta) * innerH V (modified V theta) g g -
      (boundary (modified V theta) g bp bm -
        B * V.vmax / theta * innerH V (modified V theta) g g) / 2 <=
        force (modified V theta) f g bp bm := by
  have hh := hv_pos V
  have h_delta : 0 <= V.vmax * hv V / theta := div_nonneg (mul_nonneg V.vmax_pos.le hh.le) ht.le
  have hM := modified_pos V ht
  have hf (k : Fin m) := corollary3_3 V ht hmesh k.castSucc k.succ rfl
  have hr (k : Fin m) : abs (1 - Real.sqrt (modified V theta k.castSucc) /
      Real.sqrt (modified V theta k.succ)) <= V.vmax * hv V / theta := by
    have h := corollary3_3 V ht hmesh k.succ.rev k.castSucc.rev (by
      rw [Fin.rev_succ, Fin.rev_castSucc]
      rfl)
    simpa only [ratio, modified_even] using h
  refine le_trans (le_of_eq ?_) (weighted_bound _ f g hM h_delta hp hm hB hf hr)
  rw [inner_eq_sum V _ _ hM, inner_eq_sum V _ _ hM]
  unfold loss
  field_simp
  ring

/-- Sufficient local endpoint condition for the precise constants of (5.23). -/
theorem force_lower (V : Grid (m + 1)) {theta : Real} (ht : 0 < theta)
    (hmesh : hv V <= (2 * theta / V.vmax) * Real.log 2) (f g : Values (m + 1))
    {bp bm B : Real} (hp : 0 <= bp) (hm : 0 <= bm) (hB : bp + bm <= B)
    (hbd : boundary (modified V theta) g bp bm <=
      B * V.vmax / theta * innerH V (modified V theta) g g) :
    -(B / (2 * hv V) + B * V.vmax / theta) * innerH V (modified V theta) (f - g) (f - g) -
      (2 * B * V.vmax / theta) * innerH V (modified V theta) g g <=
      force (modified V theta) f g bp bm := by
  refine le_trans ?_ (force_lower_with_boundary V ht hmesh f g hp hm hB)
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbd) (by norm_num)))

end SBE.Section5.P58.FD

namespace SBE.Section5.P58
open SBE.Section3 SBE.Section3.Spatial SBE.Section3.Velocity SBE.Section3.Discrete

/-! ### Cell averages of a fixed electric field and the fully discrete weak equations -/

variable {nx m : Nat}

/-- The two nonnegative averages of E_pos and E_neg. Splitting before averaging also
covers electric fields which change sign within one cell. -/
structure FieldData (nx : Nat) (B : Real) where
  pos : Fin nx -> Real
  neg : Fin nx -> Real
  pos_nonneg : forall i, 0 <= pos i
  neg_nonneg : forall i, 0 <= neg i
  bound : forall i, pos i + neg i <= B

variable {B : Real}

def FieldData.avg (F : FieldData nx B) (i : Fin nx) : Real := F.pos i - F.neg i

theorem FieldData.avg_bound (F : FieldData nx B) (i : Fin nx) : abs (F.avg i) <= B := by
  unfold avg
  rw [abs_le]
  constructor <;> linarith [F.pos_nonneg i, F.neg_nonneg i, F.bound i]

variable (X : Mesh nx) (V : Grid (m + 1)) (p : Params)

/-- Link the parameters of Table 2 to the actual mesh and Corollaries 3.3-3.5. -/
structure MeshData : Prop where
  valid : p.Valid
  hx : p.hx = X.hx
  hv : p.hv = Velocity.hv V
  vmax : p.vmax = V.vmax
  inv : 1 <= p.Cinv
  moment : p.C1 = Moments.C1
  resolution : Velocity.hv V <= Moments.hv1 p.theta

abbrev Density (nx : Nat) := Fin nx -> Real
abbrev MicroGrid (nx m : Nat) := Fin nx -> Values (m + 1)

def xPair (u v : Density nx) := Finset.univ.sum fun i => width X i * (u i * v i)

def vPair (M : Values (m + 1)) (f g : MicroGrid nx m) :=
  Finset.univ.sum fun i => width X i * innerH V M (f i) (g i)

def constants (rho : Density nx) : Fin nx -> Polynomial Real := fun i => Polynomial.C (rho i)

def current (g : MicroGrid nx m) : Density nx :=
  fun i => mean V (fun j => node V j * g i j)

def perp (M : Values (m + 1)) (q : MicroGrid nx m) : MicroGrid nx m :=
  fun i j => q i j - projH V M (q i) j

def penalty (M : Values (m + 1)) (rho phi : Density nx) : Real :=
  moment V M 2 / (p.theta * p.sigma_s) * p.B / 2 *
    Finset.univ.sum fun i => (rho i - rho (finRotate nx i)) * (phi i - phi (finRotate nx i))

def acceleration (F : FieldData nx B) (M : Values (m + 1)) (f g : MicroGrid nx m) : Real :=
  Finset.univ.sum fun i => width X i * FD.force M (f i) (g i) (F.pos i) (F.neg i)

/-- (4.1a,b) multiplied by dt. Test the microscopic equations by q_j/M_j and
sum with the velocity weights. Every array q is admissible since M_j > 0.
The projection in the upwind term acts on the test by self-adjointness. -/
structure Step (F : FieldData nx p.B) (side : DG.Alternating)
    (rho rho' : Density nx) (f g : MicroGrid nx m) : Prop where
  macroEq : forall phi : Density nx,
    xPair X (rho' - rho) phi + p.dt *
      (DG.Dh X side (constants (current V g)) (constants phi) +
        penalty V p (modified V p.theta) rho' phi) = 0
  microEq : forall q : MicroGrid nx m,
    p.eps ^ 2 * vPair X V (modified V p.theta) (g - f) q + p.dt *
      (p.eps * Space.upwind V (modified V p.theta) f (perp V (modified V p.theta) q) +
       p.eps * acceleration X F (modified V p.theta) f q -
       DG.DhStar X side (constants rho') (constants (current V q)) +
       Space.coupling X V p.theta F.avg rho' q + p.sigma_s * vPair X V (modified V p.theta) g q) = 0

def ZeroMean (f : MicroGrid nx m) : Prop := forall i, mean V (f i) = 0

/-- Proposition 5.8, assumption (5). In the zero-based velocity grid, 0 and
Fin.last m are the paper's grid points 1 and N_v, distinct from the exterior faces. -/
def ZeroEnds (g : MicroGrid nx m) : Prop :=
  forall i, And (g i 0 = 0) (g i (Fin.last m) = 0)

theorem ZeroEnds.boundary_eq_zero {g : MicroGrid nx m} (hg : ZeroEnds g)
    (M : Values (m + 1)) (i : Fin nx) (bp bm : Real) :
    FD.boundary M (g i) bp bm = 0 := by
  simp [FD.boundary, (hg i).1, (hg i).2]

/-- Definition 5.1 in the cell-value representation for DG1. -/
def energy (rho : Density nx) (g : MicroGrid nx m) :=
  Space.rhoSq X rho + p.eps ^ 2 * Space.sq X V (modified V p.theta) g +
    (1 - mu) * p.sigma_s * p.dt * Space.sq X V (modified V p.theta) g

section Averages
open MeasureTheory

/-- Exact cell averages for E in L-infinity. The same FieldData can instead be produced
by a positive quadrature rule whose weights sum to the cell length. -/
def FieldData.ofLInf (E : Real -> Real) (hE : MemLp E Top.top (ContinuousEnergy.space X)) :
    FieldData nx (lpNorm E Top.top (ContinuousEnergy.space X)) where
  pos i := integral (dx X i) (fun x => max (E x) 0) / width X i
  neg i := integral (dx X i) (fun x => max (-E x) 0) / width X i
  pos_nonneg i := div_nonneg (integral_nonneg fun _ => le_max_right _ _)
    (X.hx_pos.trans_le (X.lower i)).le
  neg_nonneg i := div_nonneg (integral_nonneg fun _ => le_max_right _ _)
    (X.hx_pos.trans_le (X.lower i)).le
  bound i := by
    have hw : 0 < width X i := X.hx_pos.trans_le (X.lower i)
    have hsub : dx X i <= ContinuousEnergy.space X := Measure.restrict_mono
      (Set.Icc_subset_Icc (ordered_faces X (Nat.zero_le i.val) i.isLt.le)
        (ordered_faces X i.isLt le_rfl)) le_rfl
    have : IsFiniteMeasure (dx X i) := by unfold dx cell; infer_instance
    have hi := (hE.mono_measure hsub).integrable (by simp)
    have hn : Integrable (fun x => max (-E x) 0) (dx X i) := hi.neg.pos_part
    rw [<- add_div, div_le_iff_of_pos hw, <- integral_add hi.pos_part hn]
    have hvol : (dx X i).real Set.univ = width X i := by
      unfold dx cell Measure.real
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.toReal_ofReal hw.le
    apply le_trans (b := integral (dx X i) (fun _ => lpNorm E Top.top (ContinuousEnergy.space X)))
    next =>
      apply integral_mono_ae (hi.pos_part.add hn) (integrable_const _)
      filter_upwards [(ae_mono hsub) (ae_le_lpNorm_exponent_top hE)] with x hx
      rw [Real.norm_eq_abs] at hx
      change max (E x) 0 + max (-E x) 0 <= _
      rcases le_total 0 (E x) with h | h
      next =>
        simpa [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h] using hx
      next =>
        simpa [max_eq_right h, max_eq_left (_root_.neg_nonneg.mpr h), abs_of_nonpos h] using hx
    next =>
      rw [integral_const, hvol, smul_eq_mul, mul_comm]

end Averages

theorem MeshData.ratio_mesh {X : Mesh nx} {V : Grid (m + 1)} {p : Params}
    (h : MeshData X V p) : Velocity.hv V <= 2 * p.theta / V.vmax * Real.log 2 := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : Real) < Inv.inv 2 by norm_num)
  rw [Real.log_inv] at hlog
  have hmesh := h.valid.mesh
  rw [h.hv, h.vmax] at hmesh
  refine hmesh.trans ?_
  have hvp := V.vmax_pos
  have h_theta := h.valid.theta
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2 <= Real.log 2 by linarith) h_theta.le]

/-! ### Lemma 5.7 in the array representation

Testing by q_i_j = c_i M_j removes projected transport and all velocity flux differences.
The other two spatial terms vanish by the first moment condition. -/

variable {X V p} {F : FieldData nx p.B} {side : DG.Alternating}
  {rho rho' : Density nx} {f g : MicroGrid nx m}

def liftM (M : Values (m + 1)) (c : Density nx) : MicroGrid nx m :=
  fun i j => c i * M j

private theorem perp_lift {M : Values (m + 1)} (hm : Assumption3_2 V M) (c : Density nx) :
    perp V M (liftM M c) = 0 := by
  funext i j
  change c i * M j - mean V (fun k => c i * M k) * M j = 0
  rw [mean_scale, mass_of_assumption V hm, mul_one, sub_self]

private theorem current_lift {M : Values (m + 1)} (hm : Assumption3_2 V M) (c : Density nx) :
    current V (liftM M c) = 0 := by
  funext i
  have hd := Micro.drift_mean V hm (c i)
  simpa only [current, liftM, mul_left_comm (node V _) (c i), Pi.zero_apply] using hd

private theorem coupling_lift {M : Values (m + 1)} (hm : Assumption3_2 V M)
    (theta : Real) (E r c : Density nx) :
    Space.coupling X V theta E r (liftM M c) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  refine Eq.trans ?_ (Micro.drift_mean V hm (E i * r i * c i / theta))
  unfold mean liftM
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem accel_lift {M : Values (m + 1)} (hp : forall j, 0 < M j)
    (c : Density nx) :
    acceleration X F M f (liftM M c) = 0 := by
  simp [acceleration, FD.force, liftM, mul_div_assoc, div_self (hp _).ne']

private theorem pair_lift {M : Values (m + 1)} (hp : forall j, 0 < M j)
    (u : MicroGrid nx m) (c : Density nx) :
    vPair X V M u (liftM M c) = Finset.univ.sum fun i => width X i * (c i * mean V (u i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [<- mean_scale]
  congr 1
  apply congrArg (mean V)
  funext j
  unfold liftM
  have h := hp j
  field_simp

theorem Step.zeroMean (s : Step X V p F side rho rho' f g)
    (h : p.Valid) (hf : ZeroMean V f) : ZeroMean V g := by
  let c : Density nx := fun i => mean V (g i)
  have hp := modified_pos V h.theta
  have hm := assumption3_2 V h.theta
  have he := s.microEq (liftM (modified V p.theta) c)
  rw [perp_lift hm, current_lift hm, coupling_lift hm, accel_lift hp,
    pair_lift hp, pair_lift hp] at he
  have hz : DG.DhStar X side (constants rho') (constants 0) = 0 := by
    simp [DG.DhStar, DG.volumeTerm, DG.trace, constants, jump]
  have hu : Space.upwind V (modified V p.theta) f 0 = 0 := by simp [Space.upwind]
  have hdiff (i : Fin nx) : mean V ((g - f) i) = c i := by
    change mean V (fun j => g i j - f i j) = _
    rw [mean_sub, hf i, sub_zero]
  simp only [hz, hu, hdiff, mul_zero, zero_add, sub_zero] at he
  have hden : 0 < p.eps ^ 2 + p.dt * p.sigma_s := add_pos_of_nonneg_of_pos
    (sq_nonneg _) (mul_pos h.dt h.sigma_s)
  have hs : (Finset.univ.sum fun i => width X i * (c i * c i)) = 0 := by
    apply (mul_eq_zero.mp (show (p.eps ^ 2 + p.dt * p.sigma_s) *
      (Finset.univ.sum fun i => width X i * (c i * c i)) = 0 from by
        rw [add_mul, mul_assoc p.dt]
        exact he)).resolve_left hden.ne'
  have hw (i : Fin nx) : 0 < width X i := X.hx_pos.trans_le (X.lower i)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j).le (mul_self_nonneg (c j)))).mp hs i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')

/-! ### Testing by the new solution, (5.14)-(5.16) and (5.24) -/

theorem xPair_diff (X : Mesh nx) (r s : Density nx) :
    2 * xPair X (s - r) s =
    Space.rhoSq X s - Space.rhoSq X r + Space.rhoSq X (s - r) := by
  simp only [xPair, Space.rhoSq, Pi.sub_apply, Finset.mul_sum,
    <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem vPair_diff (X : Mesh nx) (V : Grid (m + 1)) (M : Values (m + 1))
    (f g : MicroGrid nx m) :
    2 * vPair X V M (g - f) g =
      Space.sq X V M g - Space.sq X V M f + Space.sq X V M (f - g) := by
  simp only [vPair, Space.sq, innerH, mean, Pi.sub_apply, Finset.mul_sum,
    <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem parallelogram (X : Mesh nx) (V : Grid (m + 1)) (M : Values (m + 1))
    (f g : MicroGrid nx m) :
    Space.sq X V M (f - g) + Space.sq X V M (f + g) =
      2 * (Space.sq X V M f + Space.sq X V M g) := by
  simp only [Space.sq, innerH, mean, Pi.sub_apply, Pi.add_apply, Finset.mul_sum,
    <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem penalty_nonneg (h : p.Valid) (V : Grid (m + 1)) (r : Density nx) :
    0 <= penalty V p (modified V p.theta) r r := by
  have h2 : 0 <= moment V (modified V p.theta) 2 := by
    unfold moment mean
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hv_pos V).le
      (mul_nonneg (sq_nonneg (node V j)) (modified_pos V h.theta j).le)
  exact mul_nonneg (div_nonneg (mul_nonneg
    (div_nonneg h2 (mul_pos h.theta h.sigma_s).le) h.B) (by norm_num))
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- The density and current terms cancel exactly for either alternating flux. -/
theorem Step.balance (s : Step X V p F side rho rho' f g) (hg : ZeroMean V g) :
    let M := modified V p.theta
    Space.rhoSq X rho' - Space.rhoSq X rho + Space.rhoSq X (rho' - rho) +
      p.eps ^ 2 * (Space.sq X V M g - Space.sq X V M f + Space.sq X V M (f - g)) +
      2 * p.dt * (penalty V p M rho' rho' + p.eps * Space.upwind V M f g +
        p.eps * acceleration X F M f g + Space.coupling X V p.theta F.avg rho' g +
        p.sigma_s * Space.sq X V M g) = 0 := by
  dsimp only
  have ha := s.macroEq rho'
  have hb := s.microEq g
  have hq : perp V (modified V p.theta) g = g := by
    funext i j
    simp only [perp, projH, hg i, zero_mul, sub_zero]
  rw [hq] at hb
  rw [DG.lemma5_3] at ha
  rw [<- xPair_diff, <- vPair_diff]
  change _ + _ + 2 * p.dt * (_ + p.sigma_s * vPair X V (modified V p.theta) g g) = 0
  linear_combination 2 * ha + 2 * hb

/-! ### Acceleration estimate with the endpoint assumption of Proposition 5.8 -/

variable (X V p F)

/-- Equation (5.23). The telescoping term vanishes by assumption (5) at n+1.
Only the new values enter this term after adding Gamma_1 and Gamma_2. -/
theorem acceleration_lower_zeroEnds (h : MeshData X V p) (f g : MicroGrid nx m)
    (hg : ZeroEnds g) :
    let M := modified V p.theta;
    -(p.B / (2 * hv V) + p.B * V.vmax / p.theta) * Space.sq X V M (f - g) -
      (2 * p.B * V.vmax / p.theta) * Space.sq X V M g <= acceleration X F M f g := by
  dsimp only
  unfold acceleration Space.sq
  simp only [Finset.mul_sum, <- Finset.sum_sub_distrib, Pi.sub_apply]
  apply Finset.sum_le_sum
  intro i _
  have hi := FD.force_lower V h.valid.theta h.ratio_mesh (f i) (g i)
    (F.pos_nonneg i) (F.neg_nonneg i) (F.bound i) (by
      rw [hg.boundary_eq_zero]
      have hB := h.valid.B
      have ht := h.valid.theta
      have hv := V.vmax_pos
      exact mul_nonneg (by positivity) (Space.inner_nonneg V _ (g i) (modified_pos V ht)))
  have hw : 0 <= width X i := (X.hx_pos.trans_le (X.lower i)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hi hw)
  exact le_of_eq (by ring)

/-! ### Additional estimates for solutions with nonzero endpoint values -/

/-- Excess left after using the spare half of the Maxwellian ratio bound.
The sign matters. Contributions of different spatial cells may cancel. -/
def excess (g : MicroGrid nx m) : Real :=
  (Finset.univ.sum fun i =>
    width X i * FD.boundary (modified V p.theta) (g i) (F.pos i) (F.neg i)) -
    p.B * V.vmax / p.theta * Space.sq X V (modified V p.theta) g

/-- A convenient, stronger check on each cell. It compares normalized endpoint
values to the microscopic energy, and allows nonzero traces at both ends. -/
def SmallEnds (g : MicroGrid nx m) : Prop :=
  let M := modified V p.theta
  forall i, abs ((g i 0 / Real.sqrt (M 0)) ^ 2 -
      (g i (Fin.last m) / Real.sqrt (M (Fin.last m))) ^ 2) <=
    V.vmax / p.theta * innerH V M (g i) (g i)

theorem excess_nonpos {g : MicroGrid nx m} (hs : SmallEnds V p g) :
    excess X V p F g <= 0 := by
  apply sub_nonpos.mpr
  unfold Space.sq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm _ (width X i)]
  apply mul_le_mul_of_nonneg_left _ (X.hx_pos.trans_le (X.lower i)).le
  unfold FD.boundary
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_div_assoc, mul_assoc]
  exact mul_le_mul (F.avg_bound i) (hs i) (abs_nonneg _)
    ((abs_nonneg _).trans (F.avg_bound i))

theorem acceleration_lower (h : MeshData X V p) (f g : MicroGrid nx m) :
    let M := modified V p.theta;
    -(p.B / (2 * hv V) + p.B * V.vmax / p.theta) * Space.sq X V M (f - g) -
      (2 * p.B * V.vmax / p.theta) * Space.sq X V M g - excess X V p F g / 2 <=
        acceleration X F M f g := by
  dsimp only
  unfold acceleration excess Space.sq
  simp only [Finset.mul_sum, Finset.sum_div, <- Finset.sum_sub_distrib, Pi.sub_apply]
  apply Finset.sum_le_sum
  intro i _
  have hi := FD.force_lower_with_boundary V h.valid.theta h.ratio_mesh (f i) (g i)
    (F.pos_nonneg i) (F.neg_nonneg i) (F.bound i)
  have hw : 0 <= width X i := (X.hx_pos.trans_le (X.lower i)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hi hw)
  exact le_of_eq (by ring)

/-! ### Energy algebra common to the two CFL regimes -/

/-- (5.24)-(5.25), retaining the signed boundary excess r. The coefficients
cx and cv multiply the squared microscopic increment, cg and ct the new micro
energy, and cr the new density energy. -/
private theorem combine {e sigma_s t K cx cv cg ct cr r : Real}
    {R_0 R_1 G_0 G_1 dR dG P U A L : Real}
    (he : 0 <= e) (h_sigma_s : 0 < sigma_s) (ht : 0 < t) (hK : 0 <= K)
    (hR : 0 <= R_1) (hG : 0 <= G_1) (hdR : 0 <= dR) (hdG : 0 <= dG)
    (hsum : dG <= 2 * (G_0 + G_1)) (hP : 0 <= P)
    (bal : R_1 - R_0 + dR + e ^ 2 * (G_1 - G_0 + dG) +
      2 * t * (P + e * U + e * A + L + sigma_s * G_1) = 0)
    (hu : -cx * dG <= U) (ha : -cv * dG - cg * G_1 - r / 2 <= A)
    (hl : -cr * R_1 - ct * G_1 <= L)
    (hc : e * (cx + cv) <= e ^ 2 / (2 * t) + (1 - mu) * sigma_s / 4)
    (hr : cr <= K / 2) (hg : ct + e * cg - mu * sigma_s <= K / 2 * e ^ 2) :
    (1 - t * K) * (R_1 + e ^ 2 * G_1 + (1 - mu) * sigma_s * t * G_1) <=
      R_0 + e ^ 2 * G_0 + (1 - mu) * sigma_s * t * G_0 + t * e * r := by
  have hm : 0 <= 1 - mu := by norm_num [mu]
  have hc' : 2 * t * (e * (cx + cv)) <= e ^ 2 + 2 * t * ((1 - mu) * sigma_s / 4) := by
    have hc' := mul_le_mul_of_nonneg_left hc (show 0 <= 2 * t by positivity)
    rwa [mul_add (2 * t) (e ^ 2 / (2 * t)),
      mul_div_cancel_real _ (show Ne (2 * t) 0 by positivity)] at hc'
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 <= 2 * t * e by positivity)
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 <= 2 * t * e by positivity)
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 <= 2 * t by positivity)
  have hg' := mul_le_mul_of_nonneg_right hg (show 0 <= 2 * t * G_1 by positivity)
  have hr' := mul_le_mul_of_nonneg_right hr (show 0 <= 2 * t * R_1 by positivity)
  have hd := mul_le_mul_of_nonneg_right hc' hdG
  have hs := mul_le_mul_of_nonneg_left hsum (show 0 <= (1 - mu) * sigma_s * t / 2 by positivity)
  have hp : 0 <= 2 * t * P := by positivity
  have hk : 0 <= t * K * ((1 - mu) * sigma_s * t * G_1) := by positivity
  linarith only [bal, hdR, hu', ha', hl', hg', hr', hd, hs, hp, hk]

/-- Passing from the implicit factor in (5.32) or (5.37) to explicit growth.
The case K = 0 includes zero electric field. -/
private theorem iterate {E : Nat -> Real} {K t T : Real} (ht : 0 < t) (hK : 0 <= K)
    (hsmall : t * K <= 1 / 2) (hne : forall n, 0 <= E n)
    (hstep : forall n : Nat, (n + 1 : Real) * t <= T -> (1 - t * K) * E (n + 1) <= E n) :
    Energy.Growth E t (2 * K) T := by
  have step (n : Nat) (hn : (n + 1 : Real) * t <= T) :
      E (n + 1) <= (1 + 2 * K * t) * E n := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 - t * K by linarith)
    refine (hstep n hn).trans ?_
    have hp := mul_nonneg (mul_nonneg ht.le hK) (sub_nonneg.mpr hsmall)
    linarith only [mul_nonneg hp (hne n)]
  rcases hK.eq_or_lt with hz | hp
  next =>
    subst K
    simp only [mul_zero, zero_mul, add_zero, one_mul] at step
    intro n hn
    simp only [mul_zero, zero_mul, add_zero, one_mul, Real.exp_zero]
    refine And.intro (step n hn) ?_
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      exact (step n (by linarith)).trans (ih (by linarith))
  next =>
    exact Energy.growth_of_step ht (by positivity) (hne 0) step

/-- If the endpoint test is not imposed, a positive residual can be accumulated
over the time interval instead of being silently set to zero. -/
private theorem iterate_error {E R : Nat -> Real} {K t : Real} (ht : 0 < t) (hK : 0 <= K)
    (hsmall : t * K <= 1 / 2) (hne : forall n, 0 <= E n)
    (hstep : forall n, (1 - t * K) * E (n + 1) <= E n + R n) (n : Nat) :
    E n <= Real.exp (2 * K * (n * t)) *
      (E 0 + 2 * (Finset.range n).sum fun j => max (R j) 0) := by
  have hx : 0 <= t * K := mul_nonneg ht.le hK
  have hb (j : Nat) : E (j + 1) <= (1 + 2 * K * t) * E j + 2 * max (R j) 0 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 - t * K by linarith)
    have hu := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hsmall)) (hne j)
    have hv := mul_nonneg (sub_nonneg.mpr hsmall) (le_max_right (R j) 0)
    linarith only [hu, hv, le_max_left (R j) 0, hstep j]
  induction n with
  | zero => simp
  | succ n ih =>
    let S := E 0 + 2 * (Finset.range n).sum fun j => max (R j) 0
    have hs : 0 <= S := add_nonneg (hne 0) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => le_max_right _ _))
    rw [Nat.cast_succ, Finset.sum_range_succ, mul_add 2 ((Finset.range n).sum fun j => max (R j) 0),
      <- add_assoc]
    have h1 : 1 <= Real.exp (2 * K * (((n : Real) + 1) * t)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    apply (hb n).trans
    rw [mul_add (Real.exp _)]
    apply add_le_add
    next =>
      refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 <= 1 + 2 * K * t)).trans ?_
      rw [<- mul_assoc, show 2 * K * (((n : Real) + 1) * t) = 2 * K * t + 2 * K * (n * t) by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _)
          (Real.exp_pos _).le) hs
    next =>
      exact le_mul_of_one_le_left (mul_nonneg (by norm_num) (le_max_right _ _)) h1

variable {X V p F}

theorem energy_nonneg (h : p.Valid) (X : Mesh nx) (V : Grid (m + 1))
    (rho : Density nx) (g : MicroGrid nx m) : 0 <= energy X V p rho g := by
  have hr := Space.rhoSq_nonneg X rho
  have hg := Space.micro_nonneg X V _ g (modified_pos V h.theta)
  have he : 0 <= 1 - mu := by norm_num [mu]
  have hs := h.sigma_s
  have ht := h.dt
  unfold energy
  positivity

-- Common energy algebra. In Proposition 5.8, (5.23) gives r = 0.
private theorem Step.estimate (s : Step X V p F side rho rho' f g)
    (h : MeshData X V p) (hc : p.CFL) (hf : ZeroMean V f) (r : Real)
    (hforce : let M := modified V p.theta;
      -(p.B / (2 * hv V) + p.B * V.vmax / p.theta) * Space.sq X V M (f - g) -
        (2 * p.B * V.vmax / p.theta) * Space.sq X V M g - r / 2 <= acceleration X F M f g) :
    (1 - p.dt * p.rate) * energy X V p rho' g <=
      energy X V p rho f + p.dt * p.eps * r := by
  have h_theta := h.valid.theta
  have hm := modified_pos V h_theta
  have hg := s.zeroMean h.valid hf
  have control := Params.control h.valid hc
  have hk := control.1
  have hcoef := control.2.2.1
  refine Exists.elim control.2.2.2 fun a bounds => ?_
  have ha := bounds.1
  have hr := bounds.2.1
  have ht := bounds.2.2
  have hup := Space.upwind_lower X V _ f g h.inv hm
  have hmoment : absMoment V (modified V p.theta) <= Real.sqrt p.C1 * Real.sqrt p.theta := by
    rw [h.moment]
    exact (le_abs_self _).trans (Moments.corollary3_5 V h_theta h.resolution)
  have hcoup := Space.coupling_lower X V _ F.avg rho' g ha h_theta h.valid.B F.avg_bound hm hmoment
  have hsum : Space.sq X V (modified V p.theta) (f - g) <=
      2 * (Space.sq X V (modified V p.theta) f + Space.sq X V (modified V p.theta) g) := by
    rw [<- parallelogram]
    exact le_add_of_nonneg_right (Space.micro_nonneg X V _ (f + g) hm)
  rw [h.hx, h.hv, h.vmax] at hcoef
  rw [h.vmax] at ht
  exact combine h.valid.eps h.valid.sigma_s h.valid.dt hk
    (Space.rhoSq_nonneg X rho') (Space.micro_nonneg X V _ g hm)
    (Space.rhoSq_nonneg X (rho' - rho)) (Space.micro_nonneg X V _ (f - g) hm)
    hsum (penalty_nonneg h.valid V rho') (s.balance hg) hup hforce hcoup hcoef hr ht

/-- Equations (5.32) and (5.37), with the rate selected by the field regime. -/
theorem Step.energy_bound (s : Step X V p F side rho rho' f g)
    (h : MeshData X V p) (hc : p.CFL) (hf : ZeroMean V f) (hg : ZeroEnds g) :
    (1 - p.dt * p.rate) * energy X V p rho' g <= energy X V p rho f := by
  have ha := acceleration_lower_zeroEnds X V p F h f g hg
  simpa only [mul_zero, add_zero] using
    s.estimate h hc hf 0 (by simpa only [zero_div, sub_zero] using ha)

/-- For nonzero endpoints keep the signed excess in the one-step estimate. -/
theorem Step.with_boundary (s : Step X V p F side rho rho' f g)
    (h : MeshData X V p) (hc : p.CFL) (hf : ZeroMean V f) :
    (1 - p.dt * p.rate) * energy X V p rho' g <=
      energy X V p rho f + p.dt * p.eps * excess X V p F g :=
  s.estimate h hc hf _ (acceleration_lower X V p F h f g)

/-- Without a smallness hypothesis, the positive excess accumulates as an
additive error. In particular an absolute tolerance on g by itself cannot be
substituted for the weighted, relative estimate in the proposition. -/
theorem growth_with_boundary (h : MeshData X V p) (hc : p.CFL)
    (F : FieldData nx p.B) (side : DG.Alternating)
    (rho : Nat -> Density nx) (g : Nat -> MicroGrid nx m) (h_0 : ZeroMean V (g 0))
    (steps : forall n : Nat, Step X V p F side (rho n) (rho (n + 1)) (g n) (g (n + 1))) (n : Nat) :
    energy X V p (rho n) (g n) <= Real.exp (2 * p.rate * (n * p.dt)) *
      (energy X V p (rho 0) (g 0) +
        2 * (Finset.range n).sum fun j => max (p.dt * p.eps * excess X V p F (g (j + 1))) 0) := by
  have hz (j : Nat) : ZeroMean V (g j) := by
    induction j with
    | zero => exact h_0
    | succ j ih => exact (steps j).zeroMean h.valid ih
  exact iterate_error (E := fun j => energy X V p (rho j) (g j))
    (R := fun j => p.dt * p.eps * excess X V p F (g (j + 1)))
    h.valid.dt (Params.rate_nonneg h.valid) hc.growth
    (fun j => energy_nonneg h.valid X V (rho j) (g j))
    (fun j => (steps j).with_boundary h hc (hz j)) n

/-- Proposition 5.8, (5.10)-(5.13). The two rates and all six time-step cases
are selected by Params.rate and Params.CFL. Assumption (5) holds at every n,
including n = 0. The zero-mean initial data are as in Lemma 5.7. -/
theorem proposition5_8 (h : MeshData X V p) (hc : p.CFL)
    (F : FieldData nx p.B) (side : DG.Alternating)
    (rho : Nat -> Density nx) (g : Nat -> MicroGrid nx m) (T : Real)
    (h_0 : ZeroMean V (g 0))
    (steps : forall n : Nat, (n + 1 : Real) * p.dt <= T ->
      Step X V p F side (rho n) (rho (n + 1)) (g n) (g (n + 1)))
    (ends : forall n : Nat, ZeroEnds (g n)) :
    Energy.Growth (fun n => energy X V p (rho n) (g n)) p.dt (2 * p.rate) T := by
  have control := Params.control h.valid hc
  have hk := control.1
  have hh := control.2.1
  have hdt := h.valid.dt
  have hz (n : Nat) (hn : (n : Real) * p.dt <= T) : ZeroMean V (g n) := by
    induction n with
    | zero => exact h_0
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      exact (steps n hn).zeroMean h.valid (ih (by linarith))
  apply iterate hdt hk hh (fun n => energy_nonneg h.valid X V (rho n) (g n))
  intro n hn
  exact (steps n hn).energy_bound h hc (hz n (by linarith)) (ends (n + 1))

#check proposition5_8

end SBE.Section5.P58

end
