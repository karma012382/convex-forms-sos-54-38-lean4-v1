import Quartic.Split
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul zmul_one zadd_neg)

theorem sgn_congr : ∀ {n : Nat} {F G : (Fin n → Int) → Int},
    (∀ ε, (∀ i, ε i * ε i = 1) → F ε = G ε) → sgnSum n F = sgnSum n G
  | 0, _, _, h => h nil0 (fun i => absurd i.isLt (Nat.not_lt_zero _))
  | n+1, F, G, h => by
    have hc : ∀ (e : Int), e * e = 1 → ∀ ε : Fin n → Int, (∀ i, ε i * ε i = 1) →
        ∀ i, cons e ε i * cons e ε i = 1 := by
      intro e he ε hε i
      cases i with
      | mk v hv => cases v with
        | zero => exact he
        | succ v => exact hε ⟨v, Nat.lt_of_succ_lt_succ hv⟩
    show sgnSum n _ + sgnSum n _ = sgnSum n _ + sgnSum n _
    rw [sgn_congr (F := fun ε => F (cons 1 ε)) (G := fun ε => G (cons 1 ε))
        (fun ε hε => h _ (hc 1 rfl ε hε)),
      sgn_congr (F := fun ε => F (cons (-1) ε)) (G := fun ε => G (cons (-1) ε))
        (fun ε hε => h _ (hc (-1) rfl ε hε))]

theorem sgn_add : ∀ {n : Nat} (F G : (Fin n → Int) → Int),
    sgnSum n (fun ε => F ε + G ε) = sgnSum n F + sgnSum n G
  | 0, _, _ => rfl
  | n+1, F, G => by
    show sgnSum n (fun ε => F (cons 1 ε) + G (cons 1 ε))
      + sgnSum n (fun ε => F (cons (-1) ε) + G (cons (-1) ε)) = _
    rw [sgn_add (fun ε => F (cons 1 ε)) (fun ε => G (cons 1 ε)),
      sgn_add (fun ε => F (cons (-1) ε)) (fun ε => G (cons (-1) ε))]
    exact ExactArithmetic.zadd_add_add_comm _ _ _ _

theorem sgn_mul_right : ∀ {n : Nat} (F : (Fin n → Int) → Int) (c : Int),
    sgnSum n (fun ε => F ε * c) = sgnSum n F * c
  | 0, _, _ => rfl
  | n+1, F, c => by
    show sgnSum n (fun ε => F (cons 1 ε) * c) + sgnSum n (fun ε => F (cons (-1) ε) * c) = _
    rw [sgn_mul_right (fun ε => F (cons 1 ε)) c, sgn_mul_right (fun ε => F (cons (-1) ε)) c]
    exact (ExactArithmetic.zadd_mul _ _ _).symm

theorem sgn_const : ∀ (n : Nat) (c : Int), sgnSum n (fun _ => c) = Int.ofNat (2^n) * c
  | 0, c => (Int.one_mul c).symm
  | n+1, c => by
    show sgnSum n (fun _ => c) + sgnSum n (fun _ => c) = Int.ofNat (2^n * 2) * c
    rw [sgn_const n c, show Int.ofNat (2^n * 2) = Int.ofNat (2^n) * 2 from rfl]
    generalize Int.ofNat (2^n) = z
    zr [z, c]

theorem sgn_zero (n : Nat) : sgnSum n (fun _ => 0) = 0 := by rw [sgn_const, zmul_zero]

theorem sgn_nonneg : ∀ {n : Nat} {F : (Fin n → Int) → Int}, (∀ ε, 0 ≤ F ε) → 0 ≤ sgnSum n F
  | 0, _, h => h _
  | _+1, _, h => nn_add (sgn_nonneg (fun ε => h (cons 1 ε))) (sgn_nonneg (fun ε => h (cons (-1) ε)))

theorem sgn_sum {n : Nat} : ∀ {m : Nat} (F : (Fin n → Int) → Fin m → Int),
    sgnSum n (fun ε => sumF m (F ε)) = sumF m (fun i => sgnSum n (fun ε => F ε i))
  | 0, _ => sgn_zero n
  | m+1, F => by
    show sgnSum n (fun ε => F ε _ + sumF m (fun i => F ε i.succ))
      = sgnSum n (fun ε => F ε _) + sumF m (fun i => sgnSum n (fun ε => F ε i.succ))
    rw [sgn_add, sgn_sum (fun ε i => F ε i.succ)]

noncomputable def flip {n : Nat} (m : Fin n) (ε : Fin n → Int) : Fin n → Int :=
  fun i => (1 - 2 * dl m i) * ε i

theorem sgn_odd : ∀ {n : Nat} (m : Fin n) (F : (Fin n → Int) → Int),
    (∀ ε ε', (∀ i, ε i = ε' i) → F ε = F ε') → (∀ ε, F (flip m ε) = - F ε) → sgnSum n F = 0
  | 0, m, _, _, _ => absurd m.isLt (Nat.not_lt_zero _)
  | n+1, ⟨0, h0⟩, F, hx, hf => by
    show sgnSum n (fun ε => F (cons 1 ε)) + sgnSum n (fun ε => F (cons (-1) ε)) = 0
    have e : ∀ ε : Fin n → Int, F (cons (-1) ε) = F (cons 1 ε) * (-1) := by
      intro ε
      have h1 : F (cons (-1) ε) = F (flip ⟨0, h0⟩ (cons 1 ε)) := hx _ _ (fun i => by
        cases i with
        | mk v hv => cases v with
          | zero => rfl
          | succ v =>
            have hv' := Nat.lt_of_succ_lt_succ hv
            show ε ⟨v, hv'⟩ = (1 - 2 * dl ⟨0, h0⟩ (Fin.succ ⟨v, hv'⟩)) * ε ⟨v, hv'⟩
            rw [dl_zero_succ]
            generalize ε ⟨v, hv'⟩ = z; zr [z])
      rw [h1, hf]
      generalize F (cons 1 ε) = z; zr [z]
    rw [sgn_congr (F := fun ε => F (cons (-1) ε)) (fun ε _ => e ε), sgn_mul_right]
    generalize sgnSum n (fun ε => F (cons 1 ε)) = z
    zr [z]
  | n+1, ⟨v+1, hv⟩, F, hx, hf => by
    have hv' := Nat.lt_of_succ_lt_succ hv
    have key : ∀ e : Int, sgnSum n (fun ε => F (cons e ε)) = 0 := fun e =>
      sgn_odd ⟨v, hv'⟩ (fun ε => F (cons e ε))
        (fun ε ε' h => hx _ _ (fun i => by
          cases i with
          | mk w hw => cases w with
            | zero => rfl
            | succ w => exact h ⟨w, Nat.lt_of_succ_lt_succ hw⟩))
        (fun ε => by
          rw [← hf (cons e ε)]
          refine hx _ _ (fun i => ?_)
          cases i with
          | mk w hw => cases w with
            | zero =>
              show e = (1 - 2 * dl (Fin.succ ⟨v, hv'⟩) ⟨0, hw⟩) * e
              rw [dl_succ_zero]; zr [e]
            | succ w =>
              have hw' := Nat.lt_of_succ_lt_succ hw
              show (1 - 2 * dl ⟨v, hv'⟩ ⟨w, hw'⟩) * ε ⟨w, hw'⟩
                = (1 - 2 * dl (Fin.succ ⟨v, hv'⟩) (Fin.succ ⟨w, hw'⟩)) * ε ⟨w, hw'⟩
              rw [dl_succ])
    show sgnSum n (fun ε => F (cons 1 ε)) + sgnSum n (fun ε => F (cons (-1) ε)) = 0
    rw [key 1, key (-1)]; rfl

theorem sgn_two {n : Nat} (j l : Fin n) :
    sgnSum n (fun ε => ε j * ε l) = Int.ofNat (2^n) * dl j l := by
  by_cases h : j.val = l.val
  · rw [Fin.eq_of_val_eq h, dl_self, sgn_congr (G := fun _ => 1) (fun ε hε => hε l), sgn_const]
  · rw [dl_ne h, zmul_zero]
    refine sgn_odd j _ (fun ε ε' e => by show ε j * ε l = ε' j * ε' l; rw [e, e]) (fun ε => ?_)
    show (1 - 2 * dl j j) * ε j * ((1 - 2 * dl j l) * ε l) = - (ε j * ε l)
    rw [dl_self, dl_ne h]
    generalize ε j = x; generalize ε l = y; zr [x, y]

theorem sgn_four {n : Nat} (i j k l : Fin n) :
    sgnSum n (fun ε => ε i * ε j * ε k * ε l) = Int.ofNat (2^n) *
      (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k - 2 * (dl i j * dl i k * dl i l)) := by
  by_cases hij : i.val = j.val
  · have e := Fin.eq_of_val_eq hij
    subst e
    rw [sgn_congr (G := fun ε => ε k * ε l)
      (fun ε hε => by rw [hε i, Int.one_mul]), sgn_two, dl_self]
    generalize Int.ofNat (2^n) = z; generalize dl k l = x; generalize dl i k = y
    generalize dl i l = w
    zr [z, x, y, w]
  · by_cases hik : i.val = k.val
    · have e := Fin.eq_of_val_eq hik
      subst e
      rw [sgn_congr (G := fun ε => ε j * ε l) (fun ε hε => by
          have e : ε i * ε j * ε i * ε l = (ε i * ε i) * (ε j * ε l) := by
            generalize ε i = x; generalize ε j = y; generalize ε l = w; zr [x, y, w]
          rw [e, hε i, Int.one_mul]), sgn_two, dl_self, dl_ne hij, dl_comm j i, dl_ne hij]
      generalize Int.ofNat (2^n) = z; generalize dl j l = x; generalize dl i l = w
      zr [z, x, w]
    · by_cases hil : i.val = l.val
      · have e := Fin.eq_of_val_eq hil
        subst e
        rw [sgn_congr (G := fun ε => ε j * ε k) (fun ε hε => by
            have e : ε i * ε j * ε k * ε i = (ε i * ε i) * (ε j * ε k) := by
              generalize ε i = x; generalize ε j = y; generalize ε k = w; zr [x, y, w]
            rw [e, hε i, Int.one_mul]), sgn_two, dl_self, dl_ne hij, dl_ne hik]
        generalize Int.ofNat (2^n) = z; generalize dl j k = x; generalize dl k i = w
        generalize dl j i = v
        zr [z, x, w, v]
      · rw [dl_ne hij, dl_ne hik, dl_ne hil]
        refine Eq.trans (sgn_odd i _ (fun ε ε' e => by
          show ε i * ε j * ε k * ε l = ε' i * ε' j * ε' k * ε' l; rw [e, e, e, e]) (fun ε => ?_)) ?_
        · show (1 - 2 * dl i i) * ε i * ((1 - 2 * dl i j) * ε j) * ((1 - 2 * dl i k) * ε k)
            * ((1 - 2 * dl i l) * ε l) = - (ε i * ε j * ε k * ε l)
          rw [dl_self, dl_ne hij, dl_ne hik, dl_ne hil]
          generalize ε i = x; generalize ε j = y; generalize ε k = z; generalize ε l = w
          zr [x, y, z, w]
        · generalize Int.ofNat (2^n) = z; generalize dl k l = x; generalize dl j l = y
          generalize dl j k = w
          zr [z, x, y, w]

theorem collapse {n : Nat} (M : Tensor n) :
    sumF n (fun i => sumF n fun j => sumF n fun k => sumF n fun l =>
      (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k - 2 * (dl i j * dl i k * dl i l))
        * M i j k l)
    = sumF n (fun i => sumF n fun j => M i i j j + M i j i j + M i j j i)
      - 2 * sumF n (fun i => M i i i i) := by
  have h1 : ∀ i j k : Fin n, sumF n (fun l =>
      (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k - 2 * (dl i j * dl i k * dl i l))
        * M i j k l)
      = dl i j * M i j k k + dl i k * M i j k j + dl j k * M i j k i
        + dl i k * ((-2) * (dl i j * M i j k i)) := by
    intro i j k
    rw [sum_congr (g := fun l => dl i j * (dl k l * M i j k l) + dl i k * (dl j l * M i j k l)
        + dl j k * (dl i l * M i j k l) + (-2) * (dl i j * dl i k) * (dl i l * M i j k l))
      (fun l => by
        generalize M i j k l = m; generalize dl i j = d1; generalize dl k l = secondTerm
        generalize dl i k = d3; generalize dl j l = d4; generalize dl i l = d5
        generalize dl j k = d6
        zr [m, d1, secondTerm, d3, d4, d5, d6]),
      sum_add, sum_add, sum_add, sum_mul, sum_mul, sum_mul, sum_mul, sum_dl, sum_dl, sum_dl]
    generalize M i j k k = m1; generalize M i j k j = m2; generalize M i j k i = m3
    generalize dl i j = d1; generalize dl i k = d3; generalize dl j k = d6
    zr [m1, m2, m3, d1, d3, d6]
  have h2 : ∀ i j : Fin n, sumF n (fun k => dl i j * M i j k k + dl i k * M i j k j
        + dl j k * M i j k i + dl i k * ((-2) * (dl i j * M i j k i)))
      = dl i j * (sumF n (fun k => M i j k k) + (-2) * M i j i i) + (M i j i j + M i j j i) := by
    intro i j
    rw [sum_add, sum_add, sum_add, sum_mul, sum_dl, sum_dl, sum_dl]
    generalize sumF n (fun k => M i j k k) = m0
    generalize M i j i j = m1; generalize M i j j i = m2; generalize M i j i i = m3
    generalize dl i j = d1
    zr [m0, m1, m2, m3, d1]
  have h3 : ∀ i : Fin n, sumF n (fun j => dl i j * (sumF n (fun k => M i j k k)
        + (-2) * M i j i i) + (M i j i j + M i j j i))
      = sumF n (fun j => M i i j j + M i j i j + M i j j i) + (-2) * M i i i i := by
    intro i
    rw [sum_add, sum_dl, sum_add, sum_add, sum_add]
    generalize sumF n (fun k => M i i k k) = m0
    generalize sumF n (fun j => M i j i j) = m1; generalize sumF n (fun j => M i j j i) = m2
    generalize M i i i i = m3
    zr [m0, m1, m2, m3]
  rw [sum_congr (fun i => (sum_congr (fun j => (sum_congr (h1 i j)).trans (h2 i j))).trans (h3 i)),
    sum_add, sum_mul]
  generalize sumF n (fun i => sumF n fun j => M i i j j + M i j i j + M i j j i) = x
  generalize sumF n (fun i => M i i i i) = y
  zr [x, y]

theorem two_pow_pos : ∀ n : Nat, 0 < 2^n
  | 0 => Nat.zero_lt_one
  | n+1 => Nat.lt_of_lt_of_le (two_pow_pos n) (by
      show 2^n ≤ 2^n * 2
      rw [Nat.mul_two]; exact Nat.le_add_right _ _)

noncomputable def Mo {n : Nat} (T : Tensor n) (a σ : Fin n → Int) : Tensor n :=
  fun i j k l => T i j k l * (a i * a j) * ((σ k * a k) * (σ l * a l))

theorem h4_signs {n : Nat} (T : Tensor n) (a σ ε : Fin n → Int) :
    h4 T (fun i => ε i * a i) (fun i => ε i * σ i * a i)
      = sumF n fun i => sumF n fun j => sumF n fun k => sumF n fun l =>
          ε i * ε j * ε k * ε l * Mo T a σ i j k l :=
  sum_congr fun i => sum_congr fun j => sum_congr fun k => sum_congr fun l => by
    show T i j k l * (ε i * a i) * (ε j * a j) * (ε k * σ k * a k) * (ε l * σ l * a l)
      = ε i * ε j * ε k * ε l * (T i j k l * (a i * a j) * ((σ k * a k) * (σ l * a l)))
    rw [ExactArithmetic.zmul_assoc (ε k), ExactArithmetic.zmul_assoc (ε l)]
    generalize T i j k l = t; generalize σ k * a k = y1; generalize σ l * a l = y2
    generalize a i = x1; generalize a j = x2
    generalize ε i = e1; generalize ε j = e2; generalize ε k = e3; generalize ε l = e4
    zr [t, e1, e2, e3, e4, x1, x2, y1, y2]

theorem sign_average {n : Nat} {T : Tensor n} (hT : Sym4 T) (a : Fin n → Int)
    {σ : Fin n → Int} (hσ : IsSign σ) :
    sgnSum n (fun ε => h4 T (fun i => ε i * a i) (fun i => ε i * σ i * a i))
      = Int.ofNat (2^n) * (D T a + 3 * S T a σ - C T a σ) := by
  rw [sgn_congr (fun ε _ => h4_signs T a σ ε), sgn_sum,
    sum_congr (fun i => (sgn_sum _).trans (sum_congr (fun j => (sgn_sum _).trans
      (sum_congr (fun k => (sgn_sum _).trans (sum_congr (fun l => by
        rw [sgn_mul_right, sgn_four, ExactArithmetic.zmul_assoc]))))))),
    sum_congr (fun i => (sum_congr (fun j => (sum_congr (fun k => sum_mul _ _)).trans
      (sum_mul _ _))).trans (sum_mul _ _)), sum_mul, collapse]
  have h1 : ∀ i j : Fin n, Mo T a σ i i j j + Mo T a σ i j i j + Mo T a σ i j j i
      = T i i j j * (a i)^2 * (a j)^2
        + 2 * (T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2)) := by
    intro i j
    have e1 : Mo T a σ i i j j = (σ j * σ j) * (T i i j j * (a i * a i) * (a j * a j)) := by
      show T i i j j * (a i * a i) * ((σ j * a j) * (σ j * a j)) = _
      generalize T i i j j = t; generalize a i = x; generalize a j = y; generalize σ j = s
      zr [t, x, y, s]
    show _ + T i j i j * (a i * a j) * ((σ i * a i) * (σ j * a j))
      + T i j j i * (a i * a j) * ((σ j * a j) * (σ i * a i)) = _
    rw [e1, sign_sq hσ, ← hT.2.2 i j i j, ← hT.2.1 i i j j, p2, p2]
    generalize T i i j j = t; generalize a i = x; generalize a j = y; generalize σ j = s
    generalize σ i = r
    zr [t, x, y, s, r]
  have h2 : ∀ i : Fin n, Mo T a σ i i i i = T i i i i * ((a i)^2)^2 := by
    intro i
    show T i i i i * (a i * a i) * ((σ i * a i) * (σ i * a i)) = _
    have e : T i i i i * (a i * a i) * ((σ i * a i) * (σ i * a i))
        = (σ i * σ i) * (T i i i i * (a i * a i * (a i * a i))) := by
      generalize T i i i i = t; generalize a i = x; generalize σ i = s; zr [t, x, s]
    rw [e, sign_sq hσ, Int.one_mul, p2 (a i), p2]
  rw [sum_congr2 h1, sum_add2, sum_mul2, sum_congr h2, TBB_eq hT a σ]
  show _ * (_ + 2 * TAA T a σ - 2 * D T a) = _
  rw [TAA_eq hT a hσ]
  generalize Int.ofNat (2^n) = z; generalize D T a = d; generalize S T a σ = s
  generalize C T a σ = c
  zr [z, d, s, c]

theorem sign_average_5 {T : Tensor 5} (hT : Sym4 T) (a : Fin 5 → Int)
    {σ : Fin 5 → Int} (hσ : IsSign σ) :
    sgnSum 5 (fun ε => h4 T (fun i => ε i * a i) (fun i => ε i * σ i * a i))
      = 32 * (D T a + 3 * S T a σ - C T a σ) := sign_average hT a hσ

theorem row_one {n : Nat} {T : Tensor n} (hT : Sym4 T) (hC : Conv T) (a : Fin n → Int)
    {σ : Fin n → Int} (hσ : IsSign σ) : 0 ≤ D T a + 3 * S T a σ - C T a σ := by
  have h := sgn_nonneg (n := n)
    (F := fun ε => h4 T (fun i => ε i * a i) (fun i => ε i * σ i * a i)) (fun ε => hC _ _)
  rw [sign_average hT a hσ] at h
  have hp : ∃ c, 2^n = c+1 := by
    cases e : 2^n with
    | zero => exact absurd (two_pow_pos n) (by rw [e]; exact Nat.lt_irrefl 0)
    | succ c => exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hp
  rw [hc] at h
  exact nn_cancel c h

end Quartic
