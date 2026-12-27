import Quartic.Split
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul zmul_one zmul_assoc)

variable {n : Nat} {T : Tensor n}

noncomputable def v2 (X Y : Int) (i j : Fin n) : Fin n → Int := fun k => X * dl i k + Y * dl j k

theorem sum_v2 (X Y : Int) (i j : Fin n) (g : Fin n → Int) :
    sumF n (fun k => g k * v2 X Y i j k) = X * g i + Y * g j := by
  rw [sum_congr (g := fun k => X * (dl i k * g k) + Y * (dl j k * g k)) (fun k => by
      show g k * (X * dl i k + Y * dl j k) = _
      generalize g k = z; generalize dl i k = d; generalize dl j k = e
      zr [z, d, e, X, Y]),
    sum_add, sum_mul, sum_mul, sum_dl, sum_dl]

theorem h4_v2 (hT : Sym4 T) (X Y : Int) (i j : Fin n) :
    h4 T (v2 X Y i j) (v2 X (-Y) i j)
      = X * X * (X * X) * T i i i i + Y * Y * (Y * Y) * T j j j j
        - 2 * (X * X * (Y * Y) * T i i j j) := by
  obtain ⟨s1, s2, s3⟩ := hT
  have h1 : ∀ r s k : Fin n,
      sumF n (fun l => T r s k l * v2 X Y i j r * v2 X Y i j s * v2 X (-Y) i j k * v2 X (-Y) i j l)
      = (X * T r s k i + -Y * T r s k j) * v2 X Y i j r * v2 X Y i j s * v2 X (-Y) i j k := by
    intro r s k
    rw [sum_v2 X (-Y) i j (fun l => T r s k l * v2 X Y i j r * v2 X Y i j s * v2 X (-Y) i j k)]
    generalize v2 X Y i j r = a; generalize v2 X Y i j s = b; generalize v2 X (-Y) i j k = c
    generalize T r s k i = t; generalize T r s k j = u
    zr [X, Y, a, b, c, t, u]
  have h2 : ∀ r s : Fin n, sumF n (fun k => (X * T r s k i + -Y * T r s k j)
      * v2 X Y i j r * v2 X Y i j s * v2 X (-Y) i j k)
      = (X * (X * T r s i i + -Y * T r s i j) + -Y * (X * T r s j i + -Y * T r s j j))
        * v2 X Y i j r * v2 X Y i j s := by
    intro r s
    rw [sum_v2 X (-Y) i j (fun k => (X * T r s k i + -Y * T r s k j)
      * v2 X Y i j r * v2 X Y i j s)]
    generalize v2 X Y i j r = a; generalize v2 X Y i j s = b
    generalize T r s i i = t1; generalize T r s i j = t2
    generalize T r s j i = t3; generalize T r s j j = t4
    zr [X, Y, a, b, t1, t2, t3, t4]
  have h3 : ∀ r : Fin n, sumF n (fun s =>
      (X * (X * T r s i i + -Y * T r s i j) + -Y * (X * T r s j i + -Y * T r s j j))
        * v2 X Y i j r * v2 X Y i j s)
      = (X * (X * (X * T r i i i + -Y * T r i i j) + -Y * (X * T r i j i + -Y * T r i j j))
          + Y * (X * (X * T r j i i + -Y * T r j i j) + -Y * (X * T r j j i + -Y * T r j j j)))
        * v2 X Y i j r := by
    intro r
    rw [sum_v2 X Y i j (fun s =>
      (X * (X * T r s i i + -Y * T r s i j) + -Y * (X * T r s j i + -Y * T r s j j))
        * v2 X Y i j r)]
    generalize v2 X Y i j r = a
    generalize X * (X * T r i i i + -Y * T r i i j) + -Y * (X * T r i j i + -Y * T r i j j) = p
    generalize X * (X * T r j i i + -Y * T r j i j) + -Y * (X * T r j j i + -Y * T r j j j) = q
    zr [X, Y, a, p, q]
  show sumF n (fun r => sumF n fun s => sumF n fun k => sumF n fun l =>
    T r s k l * v2 X Y i j r * v2 X Y i j s * v2 X (-Y) i j k * v2 X (-Y) i j l) = _
  rw [sum_congr (fun r => (sum_congr (fun s => (sum_congr (h1 r s)).trans (h2 r s))).trans (h3 r)),
    sum_v2 X Y i j (fun r =>
      X * (X * (X * T r i i i + -Y * T r i i j) + -Y * (X * T r i j i + -Y * T r i j j))
          + Y * (X * (X * T r j i i + -Y * T r j i j) + -Y * (X * T r j j i + -Y * T r j j j)))]

  have a1 : T i i j i = T i i i j := s3 i i j i
  have a2 : T i j i i = T i i i j := (s2 i j i i).trans a1
  have a3 : T j i i i = T i i i j := (s1 j i i i).trans a2
  have b1 : T i j i j = T i i j j := s2 i j i j
  have b2 : T i j j i = T i i j j := (s3 i j j i).trans b1
  have b3 : T j i i j = T i i j j := (s1 j i i j).trans b1
  have b4 : T j i j i = T i i j j := (s1 j i j i).trans b2
  have b5 : T j j i i = T i i j j := (s2 j j i i).trans b4
  have c1 : T j i j j = T i j j j := s1 j i j j
  have c2 : T j j i j = T i j j j := (s2 j j i j).trans c1
  have c3 : T j j j i = T i j j j := (s3 j j j i).trans c2
  rw [a1, a2, a3, b1, b2, b3, b4, b5, c1, c2, c3]
  generalize T i i i i = t1; generalize T i i i j = t2; generalize T i i j j = t3
  generalize T i j j j = t4; generalize T j j j j = t5
  zr [X, Y, t1, t2, t3, t4, t5]

theorem pair_nonneg (hT : Sym4 T) (hC : Conv T) (a : Fin n → Int) (p q : Int) (i j : Fin n) :
    0 ≤ p^4 * (T i i i i * ((a i)^2)^2) + q^4 * (T j j j j * ((a j)^2)^2)
      - 2 * (p^2 * q^2 * (T i i j j * (a i)^2 * (a j)^2)) := by
  refine nn_eq (hC (v2 (p * a i) (q * a j) i j) (v2 (p * a i) (-(q * a j)) i j)) ?_
  rw [h4_v2 hT, p4, p4, p2 ((a i)^2), p2 ((a j)^2), p2, p2, p2, p2]
  generalize T i i i i = t1; generalize T i i j j = t3; generalize T j j j j = t5
  generalize a i = x; generalize a j = y
  zr [p, q, x, y, t1, t3, t5]

theorem diag_nonneg (hC : Conv T) (i j : Fin n) : 0 ≤ T i i j j := by
  have h := hC (v2 1 0 i i) (v2 1 0 j j)
  have e : h4 T (v2 1 0 i i) (v2 1 0 j j) = T i i j j := by
    show sumF n (fun r => sumF n fun s => sumF n fun k => sumF n fun l =>
      T r s k l * v2 1 0 i i r * v2 1 0 i i s * v2 1 0 j j k * v2 1 0 j j l) = _
    have z : ∀ x y : Int, 1 * x + 0 * y = x := by intro x y; zr [x, y]
    rw [sum_congr (fun r => sum_congr fun s => sum_congr fun k =>
        (sum_v2 1 0 j j (fun l => T r s k l * v2 1 0 i i r * v2 1 0 i i s * v2 1 0 j j k)).trans
          (z _ _)),
      sum_congr (fun r => sum_congr fun s =>
        (sum_v2 1 0 j j (fun k => T r s k j * v2 1 0 i i r * v2 1 0 i i s)).trans (z _ _)),
      sum_congr (fun r => (sum_v2 1 0 i i (fun s => T r s j j * v2 1 0 i i r)).trans (z _ _)),
      sum_v2 1 0 i i (fun r => T r i j j), z]
  rw [e] at h; exact h

noncomputable def Pp (σ : Fin n → Int) (i : Fin n) : Int := if σ i = 1 then 1 else 0

noncomputable def Nn (σ : Fin n → Int) (i : Fin n) : Int := if σ i = 1 then 0 else 1

theorem Pp_nn (σ : Fin n → Int) (i : Fin n) : 0 ≤ Pp σ i := by
  unfold Pp
  by_cases h : σ i = 1
  · rw [ite_eq_left h]; exact nn_nat 1
  · rw [ite_eq_right h]; exact nn_zero
theorem Nn_nn (σ : Fin n → Int) (i : Fin n) : 0 ≤ Nn σ i := by
  unfold Nn
  by_cases h : σ i = 1
  · rw [ite_eq_left h]; exact nn_zero
  · rw [ite_eq_right h]; exact nn_nat 1
theorem Pp_add_Nn (σ : Fin n → Int) (i : Fin n) : Pp σ i + Nn σ i = 1 := by
  unfold Pp Nn
  by_cases h : σ i = 1
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem sum_one : ∀ n : Nat, sumF n (fun _ => 1) = Int.ofNat n
  | 0 => rfl
  | n+1 => by
    show 1 + sumF n (fun _ => 1) = Int.ofNat (n+1)
    rw [sum_one n, ExactArithmetic.zadd_comm]; rfl

theorem counts (σ : Fin n → Int) : ∃ s t : Nat,
    sumF n (Pp σ) = Int.ofNat s ∧ sumF n (Nn σ) = Int.ofNat t ∧ s + t = n := by
  obtain ⟨s, hs⟩ := nn_ex (sum_nonneg (Pp_nn σ))
  obtain ⟨t, ht⟩ := nn_ex (sum_nonneg (Nn_nn σ))
  refine ⟨s, t, hs, ht, ?_⟩
  have h : sumF n (Pp σ) + sumF n (Nn σ) = Int.ofNat n := by
    rw [← sum_add, sum_congr (Pp_add_Nn σ), sum_one]
  rw [hs, ht] at h
  exact Int.ofNat.inj h

theorem C_eq (hT : Sym4 T) (a : Fin n → Int) {σ : Fin n → Int} (hσ : IsSign σ) :
    C T a σ = 2 * sumF n (fun i => sumF n (fun j =>
      Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2))) := by
  have h1 := sum_sym (fun i j : Fin n =>
      (Pp σ i * Nn σ j + Nn σ i * Pp σ j) * (T i i j j * (a i)^2 * (a j)^2))
    (fun i j => by
      show (Pp σ i * Nn σ j + Nn σ i * Pp σ j) * (T i i j j * (a i)^2 * (a j)^2)
        = (Pp σ j * Nn σ i + Nn σ j * Pp σ i) * (T j j i i * (a j)^2 * (a i)^2)
      rw [sym_b hT i j]
      generalize T j j i i = t; generalize (a i)^2 = x; generalize (a j)^2 = y
      generalize Pp σ i = p1; generalize Pp σ j = p2'; generalize Nn σ i = n1
      generalize Nn σ j = n2
      zr [t, x, y, p1, p2', n1, n2])
  have hd : ∀ i : Fin n, (Pp σ i * Nn σ i + Nn σ i * Pp σ i) * (T i i i i * (a i)^2 * (a i)^2)
      = 0 := by
    intro i
    have : Pp σ i * Nn σ i + Nn σ i * Pp σ i = 0 := by
      unfold Pp Nn
      by_cases h : σ i = 1
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl
    rw [this, zzero_mul]
  have ho : ∀ i j : Fin n,
      (Pp σ i * Nn σ j + Nn σ i * Pp σ j) * (T i i j j * (a i)^2 * (a j)^2)
      = if σ i = σ j then 0 else T i i j j * (a i)^2 * (a j)^2 := by
    intro i j
    unfold Pp Nn
    generalize T i i j j * (a i)^2 * (a j)^2 = z
    cases hσ i with
    | inl hi => cases hσ j with
      | inl hj =>
        rw [hi, hj, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; zr [z]
      | inr hj =>
        rw [hi, hj, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]; zr [z]
    | inr hi => cases hσ j with
      | inl hj =>
        rw [hi, hj, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]; zr [z]
      | inr hj =>
        rw [hi, hj, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; zr [z]
  rw [sum_eq_zero hd, zzero_add, lt_congr ho] at h1
  have h2 : sumF n (fun i => sumF n (fun j => Nn σ i * Pp σ j * (T i i j j * (a i)^2 * (a j)^2)))
      = sumF n (fun i => sumF n (fun j => Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2))) := by
    rw [sum_swap]
    exact sum_congr2 (fun j i => by
      rw [sym_b hT i j]
      generalize T j j i i = t; generalize (a i)^2 = x; generalize (a j)^2 = y
      generalize Nn σ i = n1; generalize Pp σ j = p1
      zr [t, x, y, n1, p1])
  have h3 : sumF n (fun i => sumF n (fun j =>
      (Pp σ i * Nn σ j + Nn σ i * Pp σ j) * (T i i j j * (a i)^2 * (a j)^2)))
      = 2 * sumF n (fun i => sumF n (fun j =>
        Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2))) := by
    rw [sum_congr2 (fun i j => ExactArithmetic.zadd_mul _ _ _), sum_add2, h2]
    generalize sumF n (fun i => sumF n (fun j =>
        Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2))) = z
    zr [z]
  rw [h3] at h1
  exact h1.symm

noncomputable def Dp (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => Pp σ i * (T i i i i * ((a i)^2)^2)
noncomputable def Dn (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => Nn σ i * (T i i i i * ((a i)^2)^2)

theorem D_eq (T : Tensor n) (a σ : Fin n → Int) : D T a = Dp T a σ + Dn T a σ := by
  show _ = sumF n _ + sumF n _
  rw [← sum_add]
  exact sum_congr (fun i => by rw [← ExactArithmetic.zadd_mul, Pp_add_Nn, Int.one_mul])

theorem Dp_nn (hC : Conv T) (a σ : Fin n → Int) : 0 ≤ Dp T a σ :=
  sum_nonneg (fun i => nn_mul (Pp_nn σ i) (nn_mul (diag_nonneg hC i i) (by
    rw [p2 ((a i)^2)]; exact nn_sq _)))
theorem Dn_nn (hC : Conv T) (a σ : Fin n → Int) : 0 ≤ Dn T a σ :=
  sum_nonneg (fun i => nn_mul (Nn_nn σ i) (nn_mul (diag_nonneg hC i i) (by
    rw [p2 ((a i)^2)]; exact nn_sq _)))

theorem pair_sum (hT : Sym4 T) (hC : Conv T) (a : Fin n → Int) {σ : Fin n → Int}
    (hσ : IsSign σ) (p q : Int) :
    0 ≤ p^4 * (sumF n (Nn σ) * Dp T a σ) + q^4 * (sumF n (Pp σ) * Dn T a σ)
      - p^2 * q^2 * C T a σ := by
  have h0 := sum_nonneg (fun i : Fin n => sum_nonneg (fun j : Fin n =>
    nn_mul (nn_mul (Pp_nn σ i) (Nn_nn σ j)) (pair_nonneg hT hC a p q i j)))
  refine nn_eq h0 ?_
  rw [sum_congr2 (g := fun i j =>
      p^4 * ((Pp σ i * (T i i i i * ((a i)^2)^2)) * Nn σ j)
      + q^4 * (Pp σ i * (Nn σ j * (T j j j j * ((a j)^2)^2)))
      + (-2) * (p^2 * q^2) * (Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2)))
    (fun i j => by
      generalize T i i i i * ((a i)^2)^2 = x; generalize T j j j j * ((a j)^2)^2 = y
      generalize T i i j j * (a i)^2 * (a j)^2 = z
      generalize Pp σ i = u; generalize Nn σ j = v
      generalize p^4 = p4'; generalize q^4 = q4'; generalize p^2 * q^2 = r
      zr [x, y, z, u, v, p4', q4', r]),
    sum_add2, sum_add2, sum_mul2, sum_mul2, sum_mul2, sum_prod, sum_prod, C_eq hT a hσ]
  show p^4 * (Dp T a σ * _) + q^4 * (_ * Dn T a σ) + _ = _
  generalize sumF n (fun i => sumF n (fun j =>
        Pp σ i * Nn σ j * (T i i j j * (a i)^2 * (a j)^2))) = z
  generalize p^4 = p4'; generalize q^4 = q4'; generalize p^2 * q^2 = r
  generalize Dp T a σ = x; generalize Dn T a σ = y
  have e : sumF n (fun i => Pp σ i) = sumF n (Pp σ) := rfl
  have e' : sumF n (fun i => Nn σ i) = sumF n (Nn σ) := rfl
  rw [e, e']
  generalize sumF n (Pp σ) = u; generalize sumF n (Nn σ) = v
  zr [x, y, z, u, v, p4', q4', r]

theorem scale {s t : Nat} (hT : Sym4 T) (hC : Conv T) (a : Fin n → Int) {σ : Fin n → Int}
    (hσ : IsSign σ) (hs : sumF n (Pp σ) = Int.ofNat s) (ht : sumF n (Nn σ) = Int.ofNat t)
    {K L : Int} (hL : 0 ≤ L) (p q : Nat)
    (h1 : L * Int.ofNat t * (Int.ofNat (p+1))^2 ≤ K * (Int.ofNat (q+1))^2)
    (h2 : L * Int.ofNat s * (Int.ofNat (q+1))^2 ≤ K * (Int.ofNat (p+1))^2) :
    L * C T a σ ≤ K * D T a := by
  apply le_of_nn
  have h := nn_mul hL (pair_sum hT hC a hσ (Int.ofNat (p+1)) (Int.ofNat (q+1)))
  have hA := nn_mul (nn_mul (nn_sq (Int.ofNat (p+1))) (nn_of_le h1)) (Dp_nn hC a σ)
  have hB := nn_mul (nn_mul (nn_sq (Int.ofNat (q+1))) (nn_of_le h2)) (Dn_nn hC a σ)
  have hsum := nn_add h (nn_add hA hB)
  rw [hs, ht] at hsum
  have hz : 0 ≤ Int.ofNat (p+1) * Int.ofNat (p+1) * (Int.ofNat (q+1) * Int.ofNat (q+1))
      * (K * D T a - L * C T a σ) := by
    refine nn_eq hsum ?_
    rw [D_eq T a σ, p4, p4, p2, p2]
    generalize Int.ofNat (p+1) = x; generalize Int.ofNat (q+1) = y
    generalize Int.ofNat s = u; generalize Int.ofNat t = v
    generalize Dp T a σ = d; generalize Dn T a σ = e; generalize C T a σ = c
    zr [x, y, u, v, d, e, c, K, L]
  have e : Int.ofNat (p+1) * Int.ofNat (p+1) * (Int.ofNat (q+1) * Int.ofNat (q+1))
      = Int.ofNat (((p+1) * (p+1) * (q+1) * q + ((p+1) * (p+1) * q + ((p+1) * p + p))) + 1) := by
    show Int.ofNat ((p+1) * (p+1) * ((q+1) * (q+1))) = _
    rw [← ExactArithmetic.nmul_assoc]
    rfl
  rw [e] at hz
  exact nn_cancel _ hz

theorem C_const (a : Fin n → Int) {σ : Fin n → Int} (h : ∀ i j, σ i = σ j) : C T a σ = 0 := by
  show 2 * _ = 0
  rw [sum_eq_zero (fun i => sum_eq_zero (fun j => by
    rw [ite_eq_left (h i j)]
    by_cases hh : i.val < j.val
    · exact ite_eq_left hh
    · exact ite_eq_right hh))]
  rfl

end Quartic
