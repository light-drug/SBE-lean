import Mathlib

theorem young1_inequality (a b : Real) :
    2 * a * b <= a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

#check young1_inequality
#check sq_nonneg

theorem young2_inequality (a b theta : Real)
  (h1 : theta > 0) :
    a * b <= theta * a ^ 2 +  1/(4*theta) * b ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (theta * a - 1/2 * b)]

#check young2_inequality
