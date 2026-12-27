import Octic.Eval
import Octic.Indef
import Octic.Rank1
import Octic.Definite
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

noncomputable def eD : Nat → List Int → Int → Int → Int
  | _, [], _, _ => 0
  | 0, x :: _, _, _ => x
  | d+1, x :: l, s, t => x * s^(d+1) + t * eD d l s t

noncomputable def len : List Int → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem eD_nil (d : Nat) (s t : Int) : eD d [] s t = 0 := by cases d <;> rfl
theorem eD_add (s t : Int) : ∀ (d : Nat) (a b : List Int), eD d (padd a b) s t = eD d a s t + eD d b s t
  | d, [], b => by rw [eD_nil, ExactArithmetic.zzero_add]; rfl
  | d, x :: a, [] => by rw [eD_nil, ExactArithmetic.zadd_zero]; rfl
  | 0, x :: a, y :: b => rfl
  | d+1, x :: a, y :: b => by
    show (x + y) * s^(d+1) + t * eD d (padd a b) s t = x * s^(d+1) + t * eD d a s t + (y * s^(d+1) + t * eD d b s t)
    rw [eD_add s t d a b]
    generalize s^(d+1) = p; generalize eD d a s t = u; generalize eD d b s t = v
    zr [x, y, p, t, u, v]
theorem eD_scal (c s t : Int) : ∀ (d : Nat) (a : List Int), eD d (pscal c a) s t = c * eD d a s t
  | d, [] => by show eD d [] s t = _; rw [eD_nil, ExactArithmetic.zmul_zero]
  | 0, x :: a => rfl
  | d+1, x :: a => by
    show c * x * s^(d+1) + t * eD d (pscal c a) s t = c * (x * s^(d+1) + t * eD d a s t)
    rw [eD_scal c s t d a]
    generalize s^(d+1) = p; generalize eD d a s t = u; zr [x, c, p, t, u]

theorem eD_up (s t : Int) : ∀ (e d : Nat) (a : List Int), len a ≤ d+1 → eD (e+d) a s t = s^e * eD d a s t
  | e, d, [], _ => by rw [eD_nil, eD_nil, ExactArithmetic.zmul_zero]
  | e, 0, x :: [], _ => by
    cases e with
    | zero => rw [pow_z]; exact (Int.one_mul x).symm
    | succ e =>
      show x * s^(e+0+1) + t * eD (e+0) [] s t = s^(e+1) * x
      rw [eD_nil, ExactArithmetic.zmul_zero, ExactArithmetic.zadd_zero]; exact ExactArithmetic.zmul_comm _ _
  | e, 0, _ :: _ :: a, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | e, d+1, x :: a, h => by
    show x * s^(e+d+1) + t * eD (e+d) a s t = s^e * (x * s^(d+1) + t * eD d a s t)
    rw [eD_up s t e d a (Nat.le_of_succ_le_succ h)]
    have hp : ∀ d, s^(e+d) = s^e * s^d := by
      intro d
      induction d with
      | zero => rw [pow_z, ExactArithmetic.zmul_one]; rfl
      | succ d ih => show s^(e+d+1) = _; rw [pow_s, ih, pow_s, ExactArithmetic.zmul_assoc]
    rw [show e+d+1 = e+(d+1) from rfl, hp]
    generalize s^e = p; generalize s^(d+1) = q; generalize eD d a s t = u; zr [x, t, p, q, u]

theorem eD_mul (s t : Int) (e : Nat) (b : List Int) (hb : len b ≤ e+1) : ∀ (d : Nat) (a : List Int),
    len a ≤ d+1 → eD (d+e) (pmul a b) s t = eD d a s t * eD e b s t
  | d, [], _ => by show eD (d+e) [] s t = _; rw [eD_nil, eD_nil, ExactArithmetic.zzero_mul]
  | 0, x :: [], _ => by
    show eD (0+e) (padd (pscal x b) [0]) s t = x * eD e b s t
    rw [eD_add, eD_scal, Nat.zero_add]
    have : eD e [0] s t = 0 := by
      cases e with
      | zero => rfl
      | succ e => show 0 * s^(e+1) + t * eD e [] s t = 0; rw [eD_nil, ExactArithmetic.zzero_mul, ExactArithmetic.zmul_zero]; rfl
    rw [this, ExactArithmetic.zadd_zero]
  | 0, _ :: _ :: a, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | d+1, x :: a, h => by
    show eD (d+1+e) (padd (pscal x b) (0 :: pmul a b)) s t = (x * s^(d+1) + t * eD d a s t) * eD e b s t
    rw [eD_add, eD_scal, eD_up s t (d+1) e b hb, show d+1+e = (d+e)+1 from Nat.succ_add d e]
    show _ + (0 * s^(d+e+1) + t * eD (d+e) (pmul a b) s t) = _
    rw [eD_mul s t e b hb d a (Nat.le_of_succ_le_succ h)]
    generalize s^(d+1) = p; generalize s^(d+e+1) = q; generalize eD e b s t = v; generalize eD d a s t = u
    zr [x, t, p, q, u, v]

noncomputable def lp (p q r u : Int) (j : Nat) : List Int := pmul (ppow [p, q] (8-j)) (ppow [r, u] j)

theorem len_pow (p q : Int) : ∀ n, n < 9 → len (ppow [p, q] n) ≤ n+1
  | 0, _ => Nat.le_refl 1
  | 1, _ => Nat.le_refl 2
  | 2, _ => Nat.le_refl 3
  | 3, _ => Nat.le_refl 4
  | 4, _ => Nat.le_refl 5
  | 5, _ => Nat.le_refl 6
  | 6, _ => Nat.le_refl 7
  | 7, _ => Nat.le_refl 8
  | 8, _ => Nat.le_refl 9
  | n+9, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 9 n))
theorem eD_pow (p q s t : Int) : ∀ n, n < 9 → eD n (ppow [p, q] n) s t = (p*s + q*t)^n
  | 0, _ => by rw [pow_z]; rfl
  | n+1, h => by
    have hn : n < 9 := Nat.lt_of_succ_lt h
    rw [pow_s, ← eD_pow p q s t n hn]
    have e1 : eD 1 [p, q] s t = p*s + q*t := by
      show p * s^1 + t * q = _; rw [pow1, ExactArithmetic.zmul_comm t q]
    rw [← e1]
    exact eD_mul s t 1 [p, q] (Nat.le_refl 2) n _ (len_pow p q n hn)

theorem eD_sum (s t : Int) : ∀ (d : Nat) (l : List Int),
    eD d l s t = sumN (d+1) (fun i => nth l i * s^(d-i) * t^i)
  | d, [] => by
    rw [eD_nil, sN_congr' (fun i => by
      show 0 * s^(d-i) * t^i = 0; rw [ExactArithmetic.zzero_mul, ExactArithmetic.zzero_mul]), sN_zero]
  | 0, x :: l => by
    show x = 0 + x * s^0 * t^0
    rw [pow_z, pow_z, ExactArithmetic.zmul_one, ExactArithmetic.zmul_one, ExactArithmetic.zzero_add]
  | d+1, x :: l => by
    rw [sN_shift]
    show x * s^(d+1) + t * eD d l s t = x * s^(d+1) * t^0 + sumN (d+1) (fun i => nth l i * s^(d+1-(i+1)) * t^(i+1))
    rw [pow_z, ExactArithmetic.zmul_one, eD_sum s t d l, ← sN_mul]
    refine congrArg (x * s^(d+1) + ·) (sN_congr' (fun i => ?_))
    rw [Nat.succ_sub_succ, pow_s]
    generalize nth l i = a; generalize s^(d-i) = b; generalize t^i = c; zr [t, a, b, c]
theorem eD_oct (l : List Int) (s t : Int) : eD 8 l s t = oct (nth l) s t := eD_sum s t 8 l

theorem lp_value (p q r u s t : Int) (j : Nat) (h : j < 9) :
    oct (nth (lp p q r u j)) s t = (p*s + q*t)^(8-j) * (r*s + u*t)^j := by
  have h8 : 8 - j < 9 := Nat.lt_succ_of_le (Nat.sub_le 8 j)
  have e : 8 - j + j = 8 := ExactArithmetic.nsub_add_cancel (Nat.le_of_lt_succ h)
  have := eD_mul s t j (ppow [r, u] j) (len_pow r u j h) (8-j) (ppow [p, q] (8-j)) (len_pow p q (8-j) h8)
  rw [e, eD_pow p q s t (8-j) h8, eD_pow r u s t j h] at this
  rw [← eD_oct]; exact this

noncomputable def comp (f : Nat → Int) (p q r u : Int) : Nat → Int :=
  fun i => sumN 9 fun j => f j * nth (lp p q r u j) i

noncomputable def pull (m : Nat → Int) (p q r u : Int) : Nat → Int := fun j => L m (nth (lp p q r u j))

theorem oct_comp (f : Nat → Int) (p q r u s t : Int) :
    oct (comp f p q r u) s t = oct f (p*s + q*t) (r*s + u*t) := by
  show sumN 9 (fun i => sumN 9 (fun j => f j * nth (lp p q r u j) i) * s^(8-i) * t^i)
    = sumN 9 (fun j => f j * (p*s + q*t)^(8-j) * (r*s + u*t)^j)
  have h1 : ∀ i, sumN 9 (fun j => f j * nth (lp p q r u j) i) * s^(8-i) * t^i
      = sumN 9 (fun j => f j * (nth (lp p q r u j) i * s^(8-i) * t^i)) := fun i => by
    rw [← sN_mulr, ← sN_mulr]
    refine sN_congr' (fun j => ?_)
    generalize f j = a; generalize nth (lp p q r u j) i = b; generalize s^(8-i) = c; generalize t^i = e
    zr [a, b, c, e]
  rw [sN_congr' h1, sN_swap]
  refine sN_congr (fun j hj => ?_)
  rw [sN_mul]
  show f j * oct (nth (lp p q r u j)) s t = _
  rw [lp_value p q r u s t j hj, ExactArithmetic.zmul_assoc]

theorem L_comp (m f : Nat → Int) (p q r u : Int) : L m (comp f p q r u) = L (pull m p q r u) f := by
  show sumN 9 (fun i => m i * sumN 9 (fun j => f j * nth (lp p q r u j) i))
    = sumN 9 (fun j => sumN 9 (fun i => m i * nth (lp p q r u j) i) * f j)
  have h1 : ∀ i, m i * sumN 9 (fun j => f j * nth (lp p q r u j) i)
      = sumN 9 (fun j => m i * nth (lp p q r u j) i * f j) := fun i => by
    rw [← sN_mul]
    refine sN_congr' (fun j => ?_)
    generalize f j = a; generalize nth (lp p q r u j) i = b; generalize m i = c; zr [a, b, c]
  rw [sN_congr' h1, sN_swap]
  exact sN_congr' (fun j => sN_mulr 9 (f j) _)

theorem one_pow : ∀ n, (1:Int)^n = 1
  | 0 => rfl
  | n+1 => by rw [pow_s, one_pow n]; rfl
theorem oct_inj {f g : Nat → Int} (h : ∀ s t, oct f s t = oct g s t) : ∀ j, j < 9 → f j = g j := by
  intro j hj
  refine ExactArithmetic.zeq_of_sub (pv_zero 9 (fun i => f i - g i) (fun a => ?_) j hj)
  have e : ∀ f : Nat → Int, oct f 1 a = pv 9 f a := fun f => sN_congr' (fun i => by
    rw [one_pow, ExactArithmetic.zmul_one])
  have h1 : pv 9 f a = pv 9 (fun i => f i - g i) a + pv 9 g a := by
    show _ = sumN 9 _ + sumN 9 _
    rw [← sN_add]
    refine sN_congr' (fun i => ?_)
    show f i * a^i = (f i - g i) * a^i + g i * a^i
    generalize f i = x; generalize g i = y; generalize a^i = z; zr [x, y, z]
  have h2 : pv 9 f a = pv 9 g a := by rw [← e, ← e]; exact h 1 a
  rw [h2] at h1
  generalize pv 9 (fun i => f i - g i) a = x at h1 ⊢
  generalize pv 9 g a = y at h1
  have : x = (x + y) - y := by zr [x, y]
  rw [this, ← h1]; exact ExactArithmetic.zsub_self y

theorem G_pull (m : Nat → Int) (p q r u a b c : Int) : G (pull m p q r u) a b c =
    G m (a*(p*p) + b*(p*r) + c*(r*r)) (2*(a*(p*q)) + b*(p*u + q*r) + 2*(c*(r*u)))
      (a*(q*q) + b*(q*u) + c*(u*u)) := by
  show L (pull m p q r u) (q4 a b c) = L m (q4 _ _ _)
  rw [← L_comp]
  refine L_congr m (oct_inj (fun s t => ?_))
  rw [oct_comp, q4_value, q4_value]
  refine congrArg (· ^ 4) ?_
  rw [pow2, pow2, pow2, pow2]
  zr [a, b, c, p, q, r, u, s, t]
theorem Dual_pull {m : Nat → Int} (h : Dual m) (p q r u : Int) : Dual (pull m p q r u) := fun a b c => by
  rw [G_pull]; exact h _ _ _
theorem Cvx_comp {f : Nat → Int} (h : Cvx f) (p q r u : Int) : Cvx (comp f p q r u) := fun s t x y => by
  rw [oct_comp, oct_comp, oct_comp]
  have e1 : p*(s+x) + q*(t+y) = (p*s + q*t) + (p*x + q*y) := by zr [p, q, s, t, x, y]
  have e2 : r*(s+x) + u*(t+y) = (r*s + u*t) + (r*x + u*y) := by zr [r, u, s, t, x, y]
  have e3 : p*(s-x) + q*(t-y) = (p*s + q*t) - (p*x + q*y) := by zr [p, q, s, t, x, y]
  have e4 : r*(s-x) + u*(t-y) = (r*s + u*t) - (r*x + u*y) := by zr [r, u, s, t, x, y]
  rw [e1, e2, e3, e4]; exact h _ _ _ _

theorem comp_adj (f : Nat → Int) (p q r u : Int) : ∀ j, j < 9 →
    comp (comp f u (-q) (-r) p) p q r u j = (p*u - q*r)^8 * f j := by
  refine oct_inj (fun s t => ?_)
  rw [oct_comp, oct_comp]
  have e1 : u*(p*s + q*t) + -q*(r*s + u*t) = (p*u - q*r) * s := by zr [p, q, r, u, s, t]
  have e2 : -r*(p*s + q*t) + p*(r*s + u*t) = (p*u - q*r) * t := by zr [p, q, r, u, s, t]
  rw [e1, e2]
  generalize p*u - q*r = D
  rw [oct_eq, oct_eq, pow8]
  zr [D, s, t, f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8]

theorem nn_div_sq {D x : Int} (hD : D ≠ 0) (h : 0 ≤ D*D*x) : 0 ≤ x := by
  cases D with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hD
    | succ n => exact nn_cancel ((n+1)*n + n) h
  | negSucc n => exact nn_cancel ((n+1)*n + n) h

theorem L_transfer {m f : Nat → Int} {p q r u : Int} (hD : p*u - q*r ≠ 0)
    (h : 0 ≤ L (pull m p q r u) (comp f u (-q) (-r) p)) : 0 ≤ L m f := by
  rw [← L_comp, L_congr m (comp_adj f p q r u)] at h
  have e : L m (fun j => (p*u - q*r)^8 * f j) = (p*u - q*r)^8 * L m f := by
    show sumN 9 (fun j => m j * ((p*u - q*r)^8 * f j)) = _ * sumN 9 _
    rw [← sN_mul]; refine sN_congr' (fun j => ?_)
    generalize (p*u - q*r)^8 = x; generalize m j = y; generalize f j = z; zr [x, y, z]
  rw [e, pow8] at h
  generalize p*u - q*r = D at h hD
  generalize L m f = x at h ⊢
  refine nn_div_sq hD (nn_div_sq hD (nn_div_sq hD (nn_div_sq hD (nn_eq h ?_))))
  zr [D, x]

theorem three_zeros {m f : Nat → Int} (hG : Dual m) (hf : Cvx f)
    (h0 : G m 1 0 1 = 0 ∨ G m 1 0 0 = 0 ∨ G m 0 1 0 = 0) : 0 ≤ L m f := by
  cases h0 with
  | inl h => exact nn_eq nn_zero (case_def f hG h).symm
  | inr h =>
    cases h with
    | inl h => exact case_rank1 hG hf h
    | inr h => exact case_indef hG hf h

theorem G_scale (m : Nat → Int) (N a b c : Int) : G m (N*a) (N*b) (N*c) = N*N*N*N * G m a b c := by
  rw [G_eq, G_eq]; zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, a, b, c, N]

theorem zero_orbit {m f : Nat → Int} (hG : Dual m) (hf : Cvx f) {a b c N p q r u : Int}
    (h0 : G m a b c = 0) (hD : p*u - q*r ≠ 0)
    (h : (N*a = p*p + r*r ∧ N*b = 2*(p*q) + 2*(r*u) ∧ N*c = q*q + u*u) ∨
         (N*a = p*p ∧ N*b = 2*(p*q) ∧ N*c = q*q) ∨
         (N*a = p*r ∧ N*b = p*u + q*r ∧ N*c = q*u)) : 0 ≤ L m f := by
  have hN : G m (N*a) (N*b) (N*c) = 0 := by rw [G_scale, h0, ExactArithmetic.zmul_zero]
  refine L_transfer hD (three_zeros (Dual_pull hG p q r u) (Cvx_comp hf _ _ _ _) ?_)
  cases h with
  | inl h =>
    refine Or.inl ?_
    refine Eq.trans ?_ hN
    rw [G_pull, h.1, h.2.1, h.2.2]
    congr 1 <;> zr [p, q, r, u]
  | inr h =>
    cases h with
    | inl h =>
      refine Or.inr (Or.inl ?_)
      refine Eq.trans ?_ hN
      rw [G_pull, h.1, h.2.1, h.2.2]
      congr 1 <;> zr [p, q, r, u]
    | inr h =>
      refine Or.inr (Or.inr ?_)
      refine Eq.trans ?_ hN
      rw [G_pull, h.1, h.2.1, h.2.2]
      congr 1 <;> zr [p, q, r, u]

theorem disc_square_zero {m f : Nat → Int} (hG : Dual m) (hf : Cvx f) {a b c k : Int}
    (h0 : G m a b c = 0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hd : b*b - 4*(a*c) = k*k ∨ b*b - 4*(a*c) = -(k*k)) : 0 ≤ L m f := by
  have nz2 : ∀ {x y : Int}, x ≠ 0 → y ≠ 0 → x*y ≠ 0 := fun h h' => ExactArithmetic.zmul_ne_zero h h'
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by
        cases hne with
        | inl h => exact absurd rfl h
        | inr h => cases h with
          | inl h => exact absurd rfl h
          | inr h => exact h
      refine zero_orbit hG hf h0 (N := c) (p := 0) (q := c) (r := 1) (u := 0) ?_ (Or.inr (Or.inl ⟨?_, ?_, rfl⟩))
      · intro e; refine hc ?_
        have : c = -(0*0 - c*1) := by zr [c]
        rw [this, e]; rfl
      · zr [c]
      · zr [c]
    · refine zero_orbit hG hf h0 (N := 1) (p := 0) (q := 1) (r := b) (u := c) ?_ (Or.inr (Or.inr ⟨?_, ?_, rfl⟩))
      · intro e; refine hb ?_
        have : b = -(0*c - 1*b) := by zr [b, c]
        rw [this, e]; rfl
      · zr [b]
      · zr [b, c]
  · have h2a : 2*a ≠ 0 := nz2 (by decide) ha
    by_cases hk : k = 0
    · subst hk
      have hd' : b*b = 4*(a*c) := by
        have : b*b = (b*b - 4*(a*c)) + 4*(a*c) := by zr [a, b, c]
        rw [this]
        have e : b*b - 4*(a*c) = 0 := by
          cases hd with
          | inl h => rw [h]; rfl
          | inr h => rw [h]; rfl
        rw [e, ExactArithmetic.zzero_add]
      refine zero_orbit hG hf h0 (N := 4*a) (p := 2*a) (q := b) (r := 0) (u := 1) ?_ (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
      · intro e; refine h2a ?_
        have : 2*a = 2*a*1 - b*0 := by zr [a, b]
        rw [this, e]
      · zr [a]
      · zr [a, b]
      · rw [hd']; zr [a, c]
    · cases hd with
      | inl hd =>
        refine zero_orbit hG hf h0 (N := 4*a) (p := 2*a) (q := b-k) (r := 2*a) (u := b+k) ?_
          (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
        · intro e; refine nz2 (nz2 (show (4:Int) ≠ 0 by decide) ha) hk ?_
          rw [← e]; zr [a, b, k]
        · zr [a]
        · zr [a, b, k]
        · have : (b-k)*(b+k) = b*b - k*k := by zr [b, k]
          rw [this, ← hd]; zr [a, b, c]
      | inr hd =>
        refine zero_orbit hG hf h0 (N := 4*a) (p := 2*a) (q := b) (r := 0) (u := k) ?_ (Or.inl ⟨?_, ?_, ?_⟩)
        · intro e; refine nz2 h2a hk ?_
          rw [← e]; zr [a, b, k]
        · zr [a]
        · zr [a, b, k]
        · have : k*k = -(b*b - 4*(a*c)) := by rw [hd]; zr [k]
          rw [this]; zr [a, b, c]

end Octic
