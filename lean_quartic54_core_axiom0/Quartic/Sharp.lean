import Quartic.Pad
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul zmul_one)

zr_lits 3000 7347 2000 9000 14694 6000 21591 34164 142164 24 84 50760

variable {n : Nat}

noncomputable def BT (m : Fin n → Fin n → Int) : Tensor n := fun i j k l =>
  dl i j * dl k l * m i k + dl i k * dl j l * m i j + dl i l * dl j k * m i j

theorem dl_move (i j : Fin n) (f : Fin n → Int) : dl i j * f i = dl i j * f j := by
  by_cases h : i.val = j.val
  · rw [Fin.eq_of_val_eq h]
  · rw [dl_ne h, zzero_mul, zzero_mul]

theorem BT_sym {m : Fin n → Fin n → Int} (hm : ∀ i j, m i j = m j i) : Sym4 (BT m) := by
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · show dl i j * dl k l * m i k + dl i k * dl j l * m i j + dl i l * dl j k * m i j
      = dl j i * dl k l * m j k + dl j k * dl i l * m j i + dl j l * dl i k * m j i
    have h := dl_move i j (fun z => m z k)
    rw [dl_comm j i, hm j i]
    have e : dl i j * dl k l * m i k = dl k l * (dl i j * m i k) := by
      generalize dl i j = a; generalize dl k l = b; generalize m i k = c; zr [a, b, c]
    rw [e, h]
    generalize dl i j = a; generalize dl k l = b; generalize m j k = c; generalize dl i k = d
    generalize dl j l = e; generalize dl i l = f; generalize dl j k = g; generalize m i j = q
    zr [a, b, c, d, e, f, g, q]
  · show dl i j * dl k l * m i k + dl i k * dl j l * m i j + dl i l * dl j k * m i j
      = dl i k * dl j l * m i j + dl i j * dl k l * m i k + dl i l * dl k j * m i k
    have h := dl_move j k (fun z => m i z)
    rw [dl_comm k j]
    have e : dl i l * dl j k * m i j = dl i l * (dl j k * m i j) := ExactArithmetic.zmul_assoc _ _ _
    rw [e, h]
    generalize dl i j = a; generalize dl k l = b; generalize m i k = c; generalize dl i k = d
    generalize dl j l = e; generalize dl i l = f; generalize dl j k = g; generalize m i j = q
    zr [a, b, c, d, e, f, g, q]
  · show dl i j * dl k l * m i k + dl i k * dl j l * m i j + dl i l * dl j k * m i j
      = dl i j * dl l k * m i l + dl i l * dl j k * m i j + dl i k * dl j l * m i j
    have h := dl_move k l (fun z => m i z)
    rw [dl_comm l k]
    have e : dl i j * dl k l * m i k = dl i j * (dl k l * m i k) := ExactArithmetic.zmul_assoc _ _ _
    rw [e, h]
    generalize dl i j = a; generalize dl k l = b; generalize m i l = c; generalize dl i k = d
    generalize dl j l = e; generalize dl i l = f; generalize dl j k = g; generalize m i j = q
    zr [a, b, c, d, e, f, g, q]

theorem h4_BT (m : Fin n → Fin n → Int) (x y : Fin n → Int) :
    h4 (BT m) x y = sumF n (fun i => sumF n fun j => m i j * (x i * x i * (y j * y j)))
      + 2 * sumF n (fun i => sumF n fun j => m i j * (x i * y i * (x j * y j))) := by
  have h1 : ∀ i j k : Fin n, sumF n (fun l => BT m i j k l * x i * x j * y k * y l)
      = dl i j * (m i k * (x i * x j * (y k * y k))) + dl i k * (m i j * (x i * x j * (y k * y j)))
        + dl j k * (m i j * (x i * x j * (y k * y i))) := by
    intro i j k
    rw [sum_congr (g := fun l => dl i j * (m i k * (x i * x j * y k)) * (dl k l * y l)
        + dl i k * (m i j * (x i * x j * y k)) * (dl j l * y l)
        + dl j k * (m i j * (x i * x j * y k)) * (dl i l * y l)) (fun l => by
          show (dl i j * dl k l * m i k + dl i k * dl j l * m i j + dl i l * dl j k * m i j)
            * x i * x j * y k * y l = _
          generalize dl i j = a; generalize dl k l = b; generalize m i k = c
          generalize dl i k = d; generalize dl j l = e; generalize dl i l = f
          generalize dl j k = g; generalize m i j = q
          generalize x i = x1; generalize x j = x2; generalize y k = y1; generalize y l = y2
          zr [a, b, c, d, e, f, g, q, x1, x2, y1, y2]),
      sum_add, sum_add, sum_mul, sum_mul, sum_mul, sum_dl, sum_dl, sum_dl]
    generalize dl i j = a; generalize m i k = c; generalize dl i k = d
    generalize dl j k = g; generalize m i j = q
    generalize x i = x1; generalize x j = x2; generalize y k = y1; generalize y j = y2
    generalize y i = y3
    zr [a, c, d, g, q, x1, x2, y1, y2, y3]
  have h2 : ∀ i j : Fin n, sumF n (fun k => dl i j * (m i k * (x i * x j * (y k * y k)))
        + dl i k * (m i j * (x i * x j * (y k * y j))) + dl j k * (m i j * (x i * x j * (y k * y i))))
      = dl i j * sumF n (fun k => m i k * (x i * x j * (y k * y k)))
        + 2 * (m i j * (x i * y i * (x j * y j))) := by
    intro i j
    rw [sum_add, sum_add, sum_mul, sum_dl, sum_dl]
    generalize sumF n (fun k => m i k * (x i * x j * (y k * y k))) = z
    generalize dl i j = a; generalize m i j = q
    generalize x i = x1; generalize x j = x2; generalize y j = y2; generalize y i = y3
    zr [z, a, q, x1, x2, y2, y3]
  have h3 : ∀ i : Fin n, sumF n (fun j => dl i j * sumF n (fun k => m i k * (x i * x j * (y k * y k)))
        + 2 * (m i j * (x i * y i * (x j * y j))))
      = sumF n (fun j => m i j * (x i * x i * (y j * y j)))
        + 2 * sumF n (fun j => m i j * (x i * y i * (x j * y j))) := by
    intro i
    rw [sum_add, sum_dl, sum_mul]
  show sumF n (fun i => sumF n fun j => sumF n fun k => sumF n fun l =>
    BT m i j k l * x i * x j * y k * y l) = _
  rw [sum_congr (fun i => (sum_congr (fun j => (sum_congr (h1 i j)).trans (h2 i j))).trans (h3 i)),
    sum_add, sum_mul]

noncomputable def blk (b : Nat) (p c q : Int) : Fin n → Fin n → Int := fun i j =>
  if i.val < b then (if j.val < b then p else c) else (if j.val < b then c else q)

theorem blk_sym (b : Nat) (p c q : Int) (i j : Fin n) : blk b p c q i j = blk b p c q j i := by
  unfold blk
  by_cases h : i.val < b
  · by_cases h' : j.val < b
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left h', ite_eq_left h]
    · rw [ite_eq_left h, ite_eq_right h', ite_eq_right h', ite_eq_left h]
  · by_cases h' : j.val < b
    · rw [ite_eq_right h, ite_eq_left h', ite_eq_left h', ite_eq_right h]
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', ite_eq_right h]

noncomputable def ones : Fin n → Int := fun _ => 1

noncomputable def bsgn (b : Nat) : Fin n → Int := fun i => if i.val < b then 1 else -1
theorem bsgn_sign (b : Nat) : IsSign (bsgn b : Fin n → Int) := fun i => by
  unfold bsgn
  by_cases h : i.val < b
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

noncomputable def T28 : Tensor 5 := BT (blk 2 3000 7347 2000)
theorem sym_T28 : Sym4 T28 := BT_sym (blk_sym 2 3000 7347 2000)

theorem poly_T28 (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Int) :
    ((3000 * (x0 * x0 * (y0 * y0)) + (3000 * (x0 * x0 * (y1 * y1)) + (7347 * (x0 * x0 * (y2 * y2)) + (7347 * (x0 * x0 * (y3 * y3)) + (7347 * (x0 * x0 * (y4 * y4)) + 0))))) +
        ((3000 * (x1 * x1 * (y0 * y0)) + (3000 * (x1 * x1 * (y1 * y1)) + (7347 * (x1 * x1 * (y2 * y2)) + (7347 * (x1 * x1 * (y3 * y3)) + (7347 * (x1 * x1 * (y4 * y4)) + 0))))) +
        ((7347 * (x2 * x2 * (y0 * y0)) + (7347 * (x2 * x2 * (y1 * y1)) + (2000 * (x2 * x2 * (y2 * y2)) + (2000 * (x2 * x2 * (y3 * y3)) + (2000 * (x2 * x2 * (y4 * y4)) + 0))))) +
        ((7347 * (x3 * x3 * (y0 * y0)) + (7347 * (x3 * x3 * (y1 * y1)) + (2000 * (x3 * x3 * (y2 * y2)) + (2000 * (x3 * x3 * (y3 * y3)) + (2000 * (x3 * x3 * (y4 * y4)) + 0))))) +
        ((7347 * (x4 * x4 * (y0 * y0)) + (7347 * (x4 * x4 * (y1 * y1)) + (2000 * (x4 * x4 * (y2 * y2)) + (2000 * (x4 * x4 * (y3 * y3)) + (2000 * (x4 * x4 * (y4 * y4)) + 0))))) +
        0)))))
      + 2 * ((3000 * (x0 * y0 * (x0 * y0)) + (3000 * (x0 * y0 * (x1 * y1)) + (7347 * (x0 * y0 * (x2 * y2)) + (7347 * (x0 * y0 * (x3 * y3)) + (7347 * (x0 * y0 * (x4 * y4)) + 0))))) +
        ((3000 * (x1 * y1 * (x0 * y0)) + (3000 * (x1 * y1 * (x1 * y1)) + (7347 * (x1 * y1 * (x2 * y2)) + (7347 * (x1 * y1 * (x3 * y3)) + (7347 * (x1 * y1 * (x4 * y4)) + 0))))) +
        ((7347 * (x2 * y2 * (x0 * y0)) + (7347 * (x2 * y2 * (x1 * y1)) + (2000 * (x2 * y2 * (x2 * y2)) + (2000 * (x2 * y2 * (x3 * y3)) + (2000 * (x2 * y2 * (x4 * y4)) + 0))))) +
        ((7347 * (x3 * y3 * (x0 * y0)) + (7347 * (x3 * y3 * (x1 * y1)) + (2000 * (x3 * y3 * (x2 * y2)) + (2000 * (x3 * y3 * (x3 * y3)) + (2000 * (x3 * y3 * (x4 * y4)) + 0))))) +
        ((7347 * (x4 * y4 * (x0 * y0)) + (7347 * (x4 * y4 * (x1 * y1)) + (2000 * (x4 * y4 * (x2 * y2)) + (2000 * (x4 * y4 * (x3 * y3)) + (2000 * (x4 * y4 * (x4 * y4)) + 0))))) +
        0)))))
    = 3000 * ((x0 * y1 - x1 * y0) * (x0 * y1 - x1 * y0))
      + 7347 * ((x0 * y2 + x2 * y0) * (x0 * y2 + x2 * y0) + (x0 * y3 + x3 * y0) * (x0 * y3 + x3 * y0) + (x0 * y4 + x4 * y0) * (x0 * y4 + x4 * y0) + (x1 * y2 + x2 * y1) * (x1 * y2 + x2 * y1) + (x1 * y3 + x3 * y1) * (x1 * y3 + x3 * y1) + (x1 * y4 + x4 * y1) * (x1 * y4 + x4 * y1))
      + 2000 * ((x2 * y3 - x3 * y2) * (x2 * y3 - x3 * y2) + (x2 * y4 - x4 * y2) * (x2 * y4 - x4 * y2) + (x3 * y4 - x4 * y3) * (x3 * y4 - x4 * y3))
      + (9000 * ((x0 * y0 + x1 * y1) * (x0 * y0 + x1 * y1)) + 14694 * ((x0 * y0 + x1 * y1) * (x2 * y2 + x3 * y3 + x4 * y4)) + 6000 * ((x2 * y2 + x3 * y3 + x4 * y4) * (x2 * y2 + x3 * y3 + x4 * y4))) := by
  zr [x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]

theorem conv_T28 : Conv T28 := fun x y => by
  have e : h4 T28 x y = _ := (h4_BT _ x y).trans
    (poly_T28 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩) (x ⟨4, by decide⟩)
      (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) (y ⟨3, by decide⟩) (y ⟨4, by decide⟩))
  rw [e]
  refine nn_add (nn_add (nn_add (nn_mul (nn_nat 3000) ?_) (nn_mul (nn_nat 7347) ?_))
    (nn_mul (nn_nat 2000) ?_)) ?_
  · exact (nn_sq _)
  · exact (nn_add (nn_add (nn_add (nn_add (nn_add (nn_sq _) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _))
  · exact (nn_add (nn_add (nn_sq _) (nn_sq _)) (nn_sq _))
  · refine nn_cancel 8999 (nn_eq (nn_add (nn_sq (9000 * (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + x ⟨1, by decide⟩ * y ⟨1, by decide⟩) + 7347 * (x ⟨2, by decide⟩ * y ⟨2, by decide⟩ + x ⟨3, by decide⟩ * y ⟨3, by decide⟩ + x ⟨4, by decide⟩ * y ⟨4, by decide⟩)))
      (nn_mul (nn_nat 21591) (nn_sq (x ⟨2, by decide⟩ * y ⟨2, by decide⟩ + x ⟨3, by decide⟩ * y ⟨3, by decide⟩ + x ⟨4, by decide⟩ * y ⟨4, by decide⟩)))) ?_)
    show _ + 21591 * _ = 9000 * _
    generalize (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + x ⟨1, by decide⟩ * y ⟨1, by decide⟩) = p; generalize (x ⟨2, by decide⟩ * y ⟨2, by decide⟩ + x ⟨3, by decide⟩ * y ⟨3, by decide⟩ + x ⟨4, by decide⟩ * y ⟨4, by decide⟩) = q
    zr [p, q]

theorem value_T28 : TAA T28 ones (bsgn 2) = -34164 ∧ TIA2 T28 ones = 142164 := by decide

theorem necessary_5 {α β : Int} (h : CoreIneq α β 5) : 0 ≤ 142164 * β - 34164 * α := by
  have := h T28 sym_T28 conv_T28 ones (bsgn 2) (bsgn_sign 2)
  rw [coreSum_eq, value_T28.1, value_T28.2] at this
  exact nn_eq this (by zr [α, β])

theorem not_core_28 : ¬ CoreIneq 118 28 5 := fun h => absurd (necessary_5 h) (by decide)

theorem TIA2_nn {T : Tensor n} (hC : Conv T) (a : Fin n → Int) : 0 ≤ TIA2 T a :=
  sum_nonneg (fun i => sum_nonneg (fun j => nn_mul (diag_nonneg hC i j) (by
    rw [p4]; exact nn_sq _)))

theorem best_integer_5 (β : Int) : CoreIneq 118 β 5 ↔ 29 ≤ β := by
  constructor
  · intro h
    apply le_of_nn
    have h1 := necessary_5 h

    cases e : β - 29 with
    | ofNat m => exact nn_nat m
    | negSucc m =>
      have hb : β = 28 - Int.ofNat m := by
        have : β = (β - 29) + 29 := by zr [β]
        rw [this, e, show Int.negSucc m = -(Int.ofNat m + 1) from rfl]
        generalize Int.ofNat m = z; zr [z]
      rw [hb] at h1
      have h2 := nn_add h1 (nn_mul (nn_nat 142164) (nn_nat m))
      have h3 : (142164 * (28 - Int.ofNat m) - 34164 * 118) + 142164 * Int.ofNat m = -50760 := by
        generalize Int.ofNat m = z; zr [z]
      exact absurd (nn_eq h2 h3) (by decide)
  · intro h T hT hC a σ hσ
    have h1 := coreIneq_5 T hT hC a σ hσ
    have h2 := nn_mul (nn_of_le h) (TIA2_nn hC a)
    refine nn_eq (nn_add h1 h2) ?_
    rw [coreSum_eq, coreSum_eq]
    generalize TAA T a σ = x; generalize TIA2 T a = y
    zr [x, y, β]

noncomputable def T6 : Tensor 6 := BT (blk 3 1 3 1)
theorem sym_T6 : Sym4 T6 := BT_sym (blk_sym 3 1 3 1)

theorem poly_T6 (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Int) :
    ((1 * (x0 * x0 * (y0 * y0)) + (1 * (x0 * x0 * (y1 * y1)) + (1 * (x0 * x0 * (y2 * y2)) + (3 * (x0 * x0 * (y3 * y3)) + (3 * (x0 * x0 * (y4 * y4)) + (3 * (x0 * x0 * (y5 * y5)) + 0)))))) +
        ((1 * (x1 * x1 * (y0 * y0)) + (1 * (x1 * x1 * (y1 * y1)) + (1 * (x1 * x1 * (y2 * y2)) + (3 * (x1 * x1 * (y3 * y3)) + (3 * (x1 * x1 * (y4 * y4)) + (3 * (x1 * x1 * (y5 * y5)) + 0)))))) +
        ((1 * (x2 * x2 * (y0 * y0)) + (1 * (x2 * x2 * (y1 * y1)) + (1 * (x2 * x2 * (y2 * y2)) + (3 * (x2 * x2 * (y3 * y3)) + (3 * (x2 * x2 * (y4 * y4)) + (3 * (x2 * x2 * (y5 * y5)) + 0)))))) +
        ((3 * (x3 * x3 * (y0 * y0)) + (3 * (x3 * x3 * (y1 * y1)) + (3 * (x3 * x3 * (y2 * y2)) + (1 * (x3 * x3 * (y3 * y3)) + (1 * (x3 * x3 * (y4 * y4)) + (1 * (x3 * x3 * (y5 * y5)) + 0)))))) +
        ((3 * (x4 * x4 * (y0 * y0)) + (3 * (x4 * x4 * (y1 * y1)) + (3 * (x4 * x4 * (y2 * y2)) + (1 * (x4 * x4 * (y3 * y3)) + (1 * (x4 * x4 * (y4 * y4)) + (1 * (x4 * x4 * (y5 * y5)) + 0)))))) +
        ((3 * (x5 * x5 * (y0 * y0)) + (3 * (x5 * x5 * (y1 * y1)) + (3 * (x5 * x5 * (y2 * y2)) + (1 * (x5 * x5 * (y3 * y3)) + (1 * (x5 * x5 * (y4 * y4)) + (1 * (x5 * x5 * (y5 * y5)) + 0)))))) +
        0))))))
      + 2 * ((1 * (x0 * y0 * (x0 * y0)) + (1 * (x0 * y0 * (x1 * y1)) + (1 * (x0 * y0 * (x2 * y2)) + (3 * (x0 * y0 * (x3 * y3)) + (3 * (x0 * y0 * (x4 * y4)) + (3 * (x0 * y0 * (x5 * y5)) + 0)))))) +
        ((1 * (x1 * y1 * (x0 * y0)) + (1 * (x1 * y1 * (x1 * y1)) + (1 * (x1 * y1 * (x2 * y2)) + (3 * (x1 * y1 * (x3 * y3)) + (3 * (x1 * y1 * (x4 * y4)) + (3 * (x1 * y1 * (x5 * y5)) + 0)))))) +
        ((1 * (x2 * y2 * (x0 * y0)) + (1 * (x2 * y2 * (x1 * y1)) + (1 * (x2 * y2 * (x2 * y2)) + (3 * (x2 * y2 * (x3 * y3)) + (3 * (x2 * y2 * (x4 * y4)) + (3 * (x2 * y2 * (x5 * y5)) + 0)))))) +
        ((3 * (x3 * y3 * (x0 * y0)) + (3 * (x3 * y3 * (x1 * y1)) + (3 * (x3 * y3 * (x2 * y2)) + (1 * (x3 * y3 * (x3 * y3)) + (1 * (x3 * y3 * (x4 * y4)) + (1 * (x3 * y3 * (x5 * y5)) + 0)))))) +
        ((3 * (x4 * y4 * (x0 * y0)) + (3 * (x4 * y4 * (x1 * y1)) + (3 * (x4 * y4 * (x2 * y2)) + (1 * (x4 * y4 * (x3 * y3)) + (1 * (x4 * y4 * (x4 * y4)) + (1 * (x4 * y4 * (x5 * y5)) + 0)))))) +
        ((3 * (x5 * y5 * (x0 * y0)) + (3 * (x5 * y5 * (x1 * y1)) + (3 * (x5 * y5 * (x2 * y2)) + (1 * (x5 * y5 * (x3 * y3)) + (1 * (x5 * y5 * (x4 * y4)) + (1 * (x5 * y5 * (x5 * y5)) + 0)))))) +
        0))))))
    = 1 * ((x0 * y1 - x1 * y0) * (x0 * y1 - x1 * y0) + (x0 * y2 - x2 * y0) * (x0 * y2 - x2 * y0) + (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1))
      + 3 * ((x0 * y3 + x3 * y0) * (x0 * y3 + x3 * y0) + (x0 * y4 + x4 * y0) * (x0 * y4 + x4 * y0) + (x0 * y5 + x5 * y0) * (x0 * y5 + x5 * y0) + (x1 * y3 + x3 * y1) * (x1 * y3 + x3 * y1) + (x1 * y4 + x4 * y1) * (x1 * y4 + x4 * y1) + (x1 * y5 + x5 * y1) * (x1 * y5 + x5 * y1) + (x2 * y3 + x3 * y2) * (x2 * y3 + x3 * y2) + (x2 * y4 + x4 * y2) * (x2 * y4 + x4 * y2) + (x2 * y5 + x5 * y2) * (x2 * y5 + x5 * y2))
      + 1 * ((x3 * y4 - x4 * y3) * (x3 * y4 - x4 * y3) + (x3 * y5 - x5 * y3) * (x3 * y5 - x5 * y3) + (x4 * y5 - x5 * y4) * (x4 * y5 - x5 * y4))
      + (3 * ((x0 * y0 + x1 * y1 + x2 * y2) * (x0 * y0 + x1 * y1 + x2 * y2)) + 6 * ((x0 * y0 + x1 * y1 + x2 * y2) * (x3 * y3 + x4 * y4 + x5 * y5)) + 3 * ((x3 * y3 + x4 * y4 + x5 * y5) * (x3 * y3 + x4 * y4 + x5 * y5))) := by
  zr [x0, x1, x2, x3, x4, x5, y0, y1, y2, y3, y4, y5]

theorem conv_T6 : Conv T6 := fun x y => by
  have e : h4 T6 x y = _ := (h4_BT _ x y).trans
    (poly_T6 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩)
      (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) (y ⟨3, by decide⟩) (y ⟨4, by decide⟩) (y ⟨5, by decide⟩))
  rw [e]
  refine nn_add (nn_add (nn_add (nn_mul (nn_nat 1) ?_) (nn_mul (nn_nat 3) ?_))
    (nn_mul (nn_nat 1) ?_)) ?_
  · exact (nn_add (nn_add (nn_sq _) (nn_sq _)) (nn_sq _))
  · exact (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_sq _) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _)) (nn_sq _))
  · exact (nn_add (nn_add (nn_sq _) (nn_sq _)) (nn_sq _))
  · exact nn_eq (nn_mul (nn_nat 3) (nn_sq ((x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + x ⟨2, by decide⟩ * y ⟨2, by decide⟩) + (x ⟨3, by decide⟩ * y ⟨3, by decide⟩ + x ⟨4, by decide⟩ * y ⟨4, by decide⟩ + x ⟨5, by decide⟩ * y ⟨5, by decide⟩)))) (by
      show 3 * _ = _
      generalize (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + x ⟨2, by decide⟩ * y ⟨2, by decide⟩) = p; generalize (x ⟨3, by decide⟩ * y ⟨3, by decide⟩ + x ⟨4, by decide⟩ * y ⟨4, by decide⟩ + x ⟨5, by decide⟩ * y ⟨5, by decide⟩) = q
      zr [p, q])

theorem value_T6 : TAA T6 ones (bsgn 3) = -24 ∧ TIA2 T6 ones = 84 := by decide

theorem necessary_6 {α β : Int} (h : CoreIneq α β 6) : 0 ≤ 84 * β - 24 * α := by
  have := h T6 sym_T6 conv_T6 ones (bsgn 3) (bsgn_sign 3)
  rw [coreSum_eq, value_T6.1, value_T6.2] at this
  exact nn_eq this (by zr [α, β])

theorem not_core_6 : ¬ CoreIneq 118 29 6 := fun h => absurd (necessary_6 h) (by decide)

theorem not_threshold_6 : ¬ CoreIneq 5 1 6 := fun h => absurd (necessary_6 h) (by decide)

theorem arith_5 : ∀ s t : Nat, s + t = 5 → s * t * (5-3)^2 < 5^2
  | s, 0, h => by have e : s = 5 := h; subst e; decide
  | s, 1, h => by have e : s = 4 := Nat.succ.inj h; subst e; decide
  | s, 2, h => by have e : s = 3 := Nat.succ.inj (Nat.succ.inj h); subst e; decide
  | s, 3, h => by have e : s = 2 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)); subst e; decide
  | s, 4, h => by
    have e : s = 1 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))); subst e; decide
  | s, 5, h => by
    have e : s = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
    subst e; decide
  | s, t+6, h => by
    have e : s + t + 1 = 0 :=
      Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
    exact Nat.noConfusion e
theorem arith_6 : 6^2 < 3 * 3 * (6-3)^2 := by decide

theorem conv_needed : ¬ ∀ T : Tensor 5, Sym4 T → ∀ a σ : Fin 5 → Int, IsSign σ →
    0 ≤ coreSum 118 29 T a σ := fun h =>
  absurd (h (BT (blk 5 (-1) (-1) (-1))) (BT_sym (blk_sym 5 (-1) (-1) (-1))) ones ones
    (fun _ => Or.inl rfl)) (by decide)

noncomputable def Tns : Tensor 5 := fun i j k l =>
  dl ⟨0, by decide⟩ l * 0 + dl ⟨0, by decide⟩ i * (dl ⟨0, by decide⟩ j
    * (dl ⟨1, by decide⟩ k * dl ⟨1, by decide⟩ l))

theorem conv_Tns : Conv Tns := fun x y => by
  have e : h4 Tns x y = x ⟨0, by decide⟩ * y ⟨1, by decide⟩ * (x ⟨0, by decide⟩ * y ⟨1, by decide⟩) := by
    have h1 : ∀ i j k l : Fin 5, Tns i j k l * x i * x j * y k * y l
        = dl ⟨0, by decide⟩ i * (x i * (dl ⟨0, by decide⟩ j * (x j
          * (dl ⟨1, by decide⟩ k * (y k * (dl ⟨1, by decide⟩ l * y l)))))) := by
      intro i j k l
      show (dl ⟨0, _⟩ l * 0 + dl ⟨0, _⟩ i * (dl ⟨0, _⟩ j * (dl ⟨1, _⟩ k * dl ⟨1, _⟩ l)))
        * x i * x j * y k * y l = _
      generalize dl (⟨0, by decide⟩ : Fin 5) i = d1; generalize dl (⟨0, by decide⟩ : Fin 5) j = secondTerm
      generalize dl (⟨1, by decide⟩ : Fin 5) k = d3; generalize dl (⟨1, by decide⟩ : Fin 5) l = d4
      generalize dl (⟨0, by decide⟩ : Fin 5) l = d5
      generalize x i = x1; generalize x j = x2; generalize y k = y1; generalize y l = y2
      zr [d1, secondTerm, d3, d4, d5, x1, x2, y1, y2]
    show sumF 5 (fun i => sumF 5 fun j => sumF 5 fun k => sumF 5 fun l =>
      Tns i j k l * x i * x j * y k * y l) = _
    have c1 : ∀ i j k : Fin 5, sumF 5 (fun l => Tns i j k l * x i * x j * y k * y l)
        = dl ⟨0, by decide⟩ i * (x i * (dl ⟨0, by decide⟩ j * (x j
          * (dl ⟨1, by decide⟩ k * (y k * y ⟨1, by decide⟩))))) := by
      intro i j k
      rw [sum_congr (h1 i j k), sum_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_mul, sum_dl]
    have c2 : ∀ i j : Fin 5, sumF 5 (fun k => sumF 5 fun l => Tns i j k l * x i * x j * y k * y l)
        = dl ⟨0, by decide⟩ i * (x i * (dl ⟨0, by decide⟩ j * (x j
          * (y ⟨1, by decide⟩ * y ⟨1, by decide⟩)))) := by
      intro i j
      rw [sum_congr (c1 i j), sum_mul, sum_mul, sum_mul, sum_mul,
        sum_dl (⟨1, by decide⟩ : Fin 5) (fun k => y k * y ⟨1, by decide⟩)]
    have c3 : ∀ i : Fin 5, sumF 5 (fun j => sumF 5 fun k => sumF 5 fun l =>
          Tns i j k l * x i * x j * y k * y l)
        = dl ⟨0, by decide⟩ i * (x i * (x ⟨0, by decide⟩
          * (y ⟨1, by decide⟩ * y ⟨1, by decide⟩))) := by
      intro i
      rw [sum_congr (c2 i), sum_mul, sum_mul,
        sum_dl (⟨0, by decide⟩ : Fin 5) (fun j => x j * (y ⟨1, by decide⟩ * y ⟨1, by decide⟩))]
    rw [sum_congr c3, sum_dl (⟨0, by decide⟩ : Fin 5)
      (fun i => x i * (x ⟨0, by decide⟩ * (y ⟨1, by decide⟩ * y ⟨1, by decide⟩)))]
    generalize x ⟨0, by decide⟩ = p; generalize y ⟨1, by decide⟩ = q
    zr [p, q]
  rw [e]; exact nn_sq _

theorem sym_needed : ¬ ∀ T : Tensor 5, Conv T → ∀ a σ : Fin 5 → Int, IsSign σ →
    0 ≤ coreSum 118 29 T a σ := fun h =>
  absurd (h Tns conv_Tns ones (bsgn 1) (bsgn_sign 1)) (by decide)

theorem halfsum_false : ¬ ∀ (T : Tensor 5), Sym4 T → ∀ a σ : Fin 5 → Int, IsSign σ →
    sgnSum 5 (fun ε => h4 T (fun i => ε i * a i) (fun i => ε i * σ i * a i))
      = 32 * (D T a + 3 * S0 T a σ - C0 T a σ) := by
  intro h
  have h1 := h T28 sym_T28 ones ones (fun _ => Or.inl rfl)
  rw [sign_average_5 sym_T28 ones (σ := ones) (fun _ => Or.inl rfl)] at h1
  exact absurd h1 (by decide)

end Quartic
