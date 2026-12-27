import Octic.Binary
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem coef_neg : ppow [1, 1, -1] 4 = [1, 4, 2, -8, -5, 8, 2, -4, 1] := rfl
theorem coef_pos : ppow [1, 1, 1] 4 = [1, 4, 10, 16, 19, 16, 10, 4, 1] := rfl

theorem coef4 : nth (ppow [1, 1, -1] 4) 4 = -5 := rfl

theorem coef5 : nth (ppow [1, 1, 1] 4) 5 = 16 := rfl

theorem coef_gen (κ : Int) : ppow [1, 1, κ] 4 =
    [1, 4, 6 + 4*κ, 4 + 12*κ, 1 + 12*κ + 6*(κ*κ), 4*κ + 12*(κ*κ), 6*(κ*κ) + 4*(κ*κ*κ), 4*(κ*κ*κ),
      κ*κ*κ*κ] := by
  rw [q4_list]
  refine cons2 rfl (cons2 rfl (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ rfl)))))))
    <;> zr [κ]

theorem G_curve (m : Nat → Int) (N u κ : Int) :
    G m (N*N) (N*u) (κ*(u*u)) = sumN 9 fun j => m j * nth (ppow [1, 1, κ] 4) j * N^(8-j) * u^j := by
  rw [G_eq, coef_gen]
  show _ = 0 + m 0 * 1 * N^8 * u^0 + m 1 * 4 * N^7 * u^1 + m 2 * (6 + 4*κ) * N^6 * u^2
    + m 3 * (4 + 12*κ) * N^5 * u^3 + m 4 * (1 + 12*κ + 6*(κ*κ)) * N^4 * u^4
    + m 5 * (4*κ + 12*(κ*κ)) * N^3 * u^5 + m 6 * (6*(κ*κ) + 4*(κ*κ*κ)) * N^2 * u^6
    + m 7 * (4*(κ*κ*κ)) * N^1 * u^7 + m 8 * (κ*κ*κ*κ) * N^0 * u^8
  rw [pow_z, pow_z, pow1, pow1, pow2, pow2, pow3, pow3, pow4, pow4, pow5, pow5, pow6, pow6, pow7, pow7,
    pow8, pow8]
  zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, N, u, κ]

theorem dual_rank1 {m : Nat → Int} (hG : Dual m) (h0 : G m 1 0 0 = 0) :
    m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 ∧ m 6 = 0 ∧ m 7 = 0 ∧ 0 ≤ m 8 := by
  have e0 : m 0 = 0 := by
    rw [← h0, G_eq]; zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

  have e1 : m 1 = 0 := by
    have : 4 * m 1 = 0 := lead3_zero (c2 := 6 * m 2) (c1 := 4 * m 3) (c0 := m 4) (fun a => by
      refine nn_eq (hG a 1 0) ?_
      rw [G_eq, e0]; zr [m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, a])
    exact eq_zero_of_cancel 3 this
  have e2 : m 2 = 0 := by
    have : 4 * m 2 = 0 := lead3_zero (c2 := 6 * m 4) (c1 := 4 * m 6) (c0 := m 8) (fun a => by
      refine nn_eq (hG a 0 1) ?_
      rw [G_eq, e0]; zr [m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, a])
    exact eq_zero_of_cancel 3 this

  have e3 : m 3 = 0 := by
    have : 4 * m 3 = 0 := lead1_zero (c0 := m 4) (fun a => by
      refine nn_eq (hG a 1 0) ?_
      rw [G_eq, e0, e1, e2]; zr [m 3, m 4, m 5, m 6, m 7, m 8, a])
    exact eq_zero_of_cancel 3 this
  have p4 : 0 ≤ m 4 := by
    refine nn_eq (hG 0 1 0) ?_
    rw [G_eq]; zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

  have e4 : m 4 = 0 := by
    have h5 : 0 ≤ -5 * m 4 := lead_nn [m 8, -4 * m 7, 2 * m 6, 8 * m 5] (fun a => by
      refine nn_eq (hG (a*a) (a*1) (-1*(1*1))) ?_
      rw [G_eq, e0, e1, e2, e3]
      show _ = m 8 + a * (-4 * m 7 + a * (2 * m 6 + a * (8 * m 5 + a * (-5 * m 4))))
      zr [m 4, m 5, m 6, m 7, m 8, a])
    refine nn_antisymm p4 (nn_cancel 4 (nn_eq h5 ?_))
    show -5 * m 4 = 5 * -(m 4); zr [m 4]

  have e5 : m 5 = 0 := by
    have : 16 * m 5 = 0 := lead3_zero (c2 := 10 * m 6) (c1 := 4 * m 7) (c0 := m 8) (fun a => by
      refine nn_eq (hG (a*a) (a*1) (1*(1*1))) ?_
      rw [G_eq, e0, e1, e2, e3, e4]; zr [m 5, m 6, m 7, m 8, a])
    exact eq_zero_of_cancel 15 this
  have e6 : m 6 = 0 := by
    have : 4 * m 6 = 0 := lead1_zero (c0 := m 8) (fun a => by
      refine nn_eq (hG a 0 1) ?_
      rw [G_eq, e0, e1, e2, e3, e4, e5]; zr [m 6, m 7, m 8, a])
    exact eq_zero_of_cancel 3 this
  have e7 : m 7 = 0 := by
    have : 4 * m 7 = 0 := lead1_zero (c0 := m 8) (fun b => by
      refine nn_eq (hG 0 b 1) ?_
      rw [G_eq, e0, e1, e2, e3, e4, e5, e6]; zr [m 7, m 8, b])
    exact eq_zero_of_cancel 3 this
  refine ⟨e0, e1, e2, e3, e4, e5, e6, e7, nn_eq (hG 0 0 1) ?_⟩
  rw [G_eq]; zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

theorem case_rank1 {m f : Nat → Int} (hG : Dual m) (hf : Cvx f) (h0 : G m 1 0 0 = 0) : 0 ≤ L m f := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, p8⟩ := dual_rank1 hG h0
  refine nn_eq (nn_mul p8 (cvx_end' hf).1) ?_
  rw [L_eq, e0, e1, e2, e3, e4, e5, e6, e7]
  zr [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, m 8]

theorem case_rank1' {m f : Nat → Int} (hG : Dual m) (hf : Cvx f) (h0 : G m 0 0 1 = 0) : 0 ≤ L m f := by
  rw [← L_rev]; exact case_rank1 (Dual_rev hG) (Cvx_rev hf) (by rw [G_rev]; exact h0)

end Octic
