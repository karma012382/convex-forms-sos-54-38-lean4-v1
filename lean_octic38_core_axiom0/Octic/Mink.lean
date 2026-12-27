import Octic.Base
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem mink_id (a b c d : Int) :
    (a*c - b*d)^2 - (a^2 - b^2)*(c^2 - d^2) = (a*d - b*c)^2 ∧ 0 ≤ (a*d - b*c)^2 := by
  rw [pow2, pow2, pow2, pow2, pow2, pow2]
  exact ⟨by zr [a, b, c, d], nn_sq _⟩

noncomputable def Bf (a b c s t s' t' : Int) : Int := a*(s*s') + b*(s*t' + t*s') + c*(t*t')

theorem mink_form (a b c s t s' t' : Int) :
    Bf a b c s t s' t' * Bf a b c s t s' t' - Bf a b c s t s t * Bf a b c s' t' s' t'
      = (b*b - a*c) * ((s*t' - t*s') * (s*t' - t*s')) := by
  show (a*(s*s') + b*(s*t' + t*s') + c*(t*t')) * (a*(s*s') + b*(s*t' + t*s') + c*(t*t'))
    - (a*(s*s) + b*(s*t + t*s) + c*(t*t)) * (a*(s'*s') + b*(s'*t' + t'*s') + c*(t'*t')) = _
  zr [a, b, c, s, t, s', t']

theorem sandwich {a b c : Int} (hB : a*c ≤ b*b) (s t s' t' : Int) :
    Bf a b c s t s t * Bf a b c s' t' s' t' ≤ Bf a b c s t s' t' * Bf a b c s t s' t' :=
  le_of_nn (nn_eq (nn_mul (nn_of_le hB) (nn_sq (s*t' - t*s'))) (mink_form a b c s t s' t').symm)

theorem mink_pos {a b c d : Int} (h1 : 0 ≤ a - b) (h2 : 0 ≤ a + b) (h3 : 0 ≤ c - d) (h4 : 0 ≤ c + d) :
    0 ≤ a*c - b*d :=
  nn_cancel 1 (nn_eq (nn_add (nn_mul h1 h4) (nn_mul h2 h3))
    (by show _ = 2 * (a*c - b*d); zr [a, b, c, d]))

theorem le_of_sq {x y : Int} (hx : 0 ≤ x) (h : 0 ≤ x*x - y*y) : 0 ≤ x - y :=
  nn_eq (nn_of_sq (Y := -y) hx (nn_eq h (by zr [x, y]))) (by zr [x, y])

theorem mink_cross {a b c d p r : Int} (h1 : 0 ≤ a - b) (h2 : 0 ≤ a + b) (h3 : 0 ≤ c - d) (h4 : 0 ≤ c + d)
    (hp : 0 ≤ (a*a - b*b) - p*p) (hr : 0 ≤ (c*c - d*d) - r*r) : 0 ≤ (a*c - b*d) - p*r := by
  refine le_of_sq (mink_pos h1 h2 h3 h4) (nn_eq (nn_add (nn_add (nn_sq (a*d - b*c))
    (nn_mul hp (nn_mul h3 h4))) (nn_mul (nn_sq p) hr)) ?_)
  zr [a, b, c, d, p, r]

theorem rev_tri2 {a b c d p r : Int} (h1 : 0 ≤ a - b) (h2 : 0 ≤ a + b) (h3 : 0 ≤ c - d) (h4 : 0 ≤ c + d)
    (hp : 0 ≤ (a*a - b*b) - p*p) (hr : 0 ≤ (c*c - d*d) - r*r) :
    0 ≤ ((a+c)*(a+c) - (b+d)*(b+d)) - (p+r)*(p+r) := by
  refine nn_eq (nn_add (nn_add hp hr) (nn_mul (nn_nat 2) (mink_cross h1 h2 h3 h4 hp hr))) ?_
  show _ + 2 * _ = _; zr [a, b, c, d, p, r]

noncomputable def All {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: l => P x ∧ All P l

def Fwd (t : Int × Int × Int) : Prop :=
  0 ≤ t.1 - t.2.1 ∧ 0 ≤ t.1 + t.2.1 ∧ 0 ≤ (t.1*t.1 - t.2.1*t.2.1) - t.2.2*t.2.2

theorem rev_tri_list : ∀ l : List (Int × Int × Int), All Fwd l →
    Fwd (lsum (·.1) l, lsum (·.2.1) l, lsum (·.2.2) l)
  | [], _ => ⟨by decide, by decide, by decide⟩
  | (a, b, p) :: l, h => by
    obtain ⟨⟨h1, h2, hp⟩, hl⟩ := h
    obtain ⟨h3, h4, hr⟩ := rev_tri_list l hl
    have h1 : 0 ≤ a - b := h1
    have h2 : 0 ≤ a + b := h2
    have hp : 0 ≤ (a*a - b*b) - p*p := hp
    show 0 ≤ (a + lsum (·.1) l) - (b + lsum (·.2.1) l) ∧ 0 ≤ (a + lsum (·.1) l) + (b + lsum (·.2.1) l) ∧
      0 ≤ ((a + lsum (·.1) l)*(a + lsum (·.1) l) - (b + lsum (·.2.1) l)*(b + lsum (·.2.1) l))
        - (p + lsum (·.2.2) l)*(p + lsum (·.2.2) l)
    have h3 : 0 ≤ lsum (·.1) l - lsum (·.2.1) l := h3
    have h4 : 0 ≤ lsum (·.1) l + lsum (·.2.1) l := h4
    have hr : 0 ≤ (lsum (·.1) l*lsum (·.1) l - lsum (·.2.1) l*lsum (·.2.1) l) - lsum (·.2.2) l*lsum (·.2.2) l := hr
    generalize lsum (·.1) l = c at *
    generalize lsum (·.2.1) l = d at *
    generalize lsum (·.2.2) l = r at *
    exact ⟨nn_eq (nn_add h1 h3) (by zr [a, b, c, d]), nn_eq (nn_add h2 h4) (by zr [a, b, c, d]),
      rev_tri2 h1 h2 h3 h4 hp hr⟩

def PosTerm (t : Int × (Int × Int) × Int) : Prop :=
  t.1 * t.1 = 1 ∧ 0 ≤ t.1 * t.2.1.1 ∧ 0 ≤ t.2.2 ∧
    t.2.1.1*t.2.1.1 - t.2.1.2*t.2.1.2 = t.2.2*t.2.2

noncomputable def k3 (k : Int) : Int := k*k*k
noncomputable def k4 (k : Int) : Int := k*k*(k*k)

theorem k3_nn {k : Int} (h : 0 ≤ k) : 0 ≤ k3 k := nn_mul (nn_mul h h) h

theorem abs_le_of_diff {x y k : Int} (hx : 0 ≤ x) (h : x*x - y*y = k*k) : 0 ≤ x - y ∧ 0 ≤ x + y :=
  ⟨le_of_sq hx (by rw [h]; exact nn_sq k), nn_of_sq hx (by rw [h]; exact nn_sq k)⟩

theorem Qplus_bound (l : List (Int × (Int × Int) × Int)) (h : All PosTerm l) :
    (lsum (fun t => k4 t.2.2) l) * (lsum (fun t => k4 t.2.2) l) ≤
      (csq (lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l, lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l)).1 := by
  have key : ∀ l : List (Int × (Int × Int) × Int), All PosTerm l →
      Fwd (lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l, lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l,
        lsum (fun t => k4 t.2.2) l) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨by decide, by decide, by decide⟩
    | cons t l ih =>
      intro h
      obtain ⟨⟨he, ha, hk, hw⟩, hl⟩ := h
      obtain ⟨h3, h4, hr⟩ := ih hl
      obtain ⟨e, ⟨a, b⟩, k⟩ := t
      have he : e * e = 1 := he
      have ha : 0 ≤ e * a := ha
      have hk : 0 ≤ k := hk
      have hw : a*a - b*b = k*k := hw
      have hw' : (e*a)*(e*a) - (e*b)*(e*b) = k*k := by
        have : (e*a)*(e*a) - (e*b)*(e*b) = (e*e) * (a*a - b*b) := by zr [e, a, b]
        rw [this, he, Int.one_mul, hw]
      obtain ⟨d1, secondTerm⟩ := abs_le_of_diff ha hw'
      have h1 : 0 ≤ e * k3 k * a - e * k3 k * b := nn_eq (nn_mul (k3_nn hk) d1) (by
        generalize k3 k = u; zr [e, a, b, u])
      have h2 : 0 ≤ e * k3 k * a + e * k3 k * b := nn_eq (nn_mul (k3_nn hk) secondTerm) (by
        generalize k3 k = u; zr [e, a, b, u])
      have hp : 0 ≤ ((e * k3 k * a)*(e * k3 k * a) - (e * k3 k * b)*(e * k3 k * b)) - k4 k * k4 k := by
        refine nn_eq nn_zero ?_
        have : (e * k3 k * a)*(e * k3 k * a) - (e * k3 k * b)*(e * k3 k * b)
            = (k3 k * k3 k) * ((e*a)*(e*a) - (e*b)*(e*b)) := by generalize k3 k = u; zr [e, a, b, u]
        rw [this, hw']; show 0 = (k*k*k)*(k*k*k)*(k*k) - (k*k*(k*k))*(k*k*(k*k)); zr [k]
      show Fwd (e * k3 k * a + lsum _ l, e * k3 k * b + lsum _ l, k4 k + lsum _ l)
      have h3 : 0 ≤ lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l - lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l := h3
      have h4 : 0 ≤ lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l + lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l := h4
      have hr : 0 ≤ (lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l
        - lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l)
        - lsum (fun t => k4 t.2.2) l * lsum (fun t => k4 t.2.2) l := hr
      generalize lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l = c at *
      generalize lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l = d at *
      generalize lsum (fun t => k4 t.2.2) l = r at *
      generalize e * k3 k * a = x at *
      generalize e * k3 k * b = y at *
      generalize k4 k = p at *
      exact ⟨nn_eq (nn_add h1 h3) (by show _ = x + c - (y + d); zr [x, y, c, d]),
        nn_eq (nn_add h2 h4) (by show _ = x + c + (y + d); zr [x, y, c, d]), rev_tri2 h1 h2 h3 h4 hp hr⟩
  exact le_of_nn (key l h).2.2

theorem Qminus_bound (l : List (Int × (Int × Int) × Int))
    (h : All (fun t => t.1 * t.1 = 1 ∧ 0 ≤ t.1 * t.2.1.2 ∧ 0 ≤ t.2.2 ∧
      -(t.2.1.1*t.2.1.1 - t.2.1.2*t.2.1.2) = t.2.2*t.2.2) l) :
    (lsum (fun t => k4 t.2.2) l) * (lsum (fun t => k4 t.2.2) l) ≤
      -(csq (lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l, lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l)).1 := by

  let sw : (Int × (Int × Int) × Int) → (Int × (Int × Int) × Int) := fun t => (t.1, (t.2.1.2, t.2.1.1), t.2.2)
  have hl : ∀ l : List (Int × (Int × Int) × Int), All (fun t => t.1 * t.1 = 1 ∧ 0 ≤ t.1 * t.2.1.2 ∧
      0 ≤ t.2.2 ∧ -(t.2.1.1*t.2.1.1 - t.2.1.2*t.2.1.2) = t.2.2*t.2.2) l → All PosTerm (l.map sw) := by
    intro l
    induction l with
    | nil => intro _; exact trivial
    | cons t l ih =>
      intro h
      refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, ?_⟩, ih h.2⟩
      obtain ⟨e, ⟨a, b⟩, k⟩ := t
      have hw : -(a*a - b*b) = k*k := h.1.2.2.2
      show b*b - a*a = k*k
      rw [← hw]; zr [a, b]
  have hs : ∀ (φ ψ : Int × (Int × Int) × Int → Int), (∀ t, φ (sw t) = ψ t) →
      ∀ l : List (Int × (Int × Int) × Int), lsum φ (l.map sw) = lsum ψ l := by
    intro φ ψ e l
    induction l with
    | nil => rfl
    | cons t l ih => show φ (sw t) + lsum φ (l.map sw) = ψ t + lsum ψ l; rw [e, ih]
  have := Qplus_bound (l.map sw) (hl l h)
  rw [hs _ (fun t => k4 t.2.2) (fun _ => rfl) l, hs _ (fun t => t.1 * k3 t.2.2 * t.2.1.2) (fun _ => rfl) l,
    hs _ (fun t => t.1 * k3 t.2.2 * t.2.1.1) (fun _ => rfl) l] at this
  refine le_of_nn (nn_eq (nn_of_le this) ?_)
  show (lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l
    - lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l) - _
    = -(lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l
    - lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l * lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l) - _
  generalize lsum (fun t => t.1 * k3 t.2.2 * t.2.1.1) l = x
  generalize lsum (fun t => t.1 * k3 t.2.2 * t.2.1.2) l = y
  generalize lsum (fun t => k4 t.2.2) l * lsum (fun t => k4 t.2.2) l = z
  zr [x, y, z]

theorem quartic_id (w : Cx) : cn w * cn w + (csq (csq w)).1 = 2 * ((csq w).1 * (csq w).1) := by
  obtain ⟨x, y⟩ := w
  show (x*x + y*y) * (x*x + y*y) + ((x*x - y*y)*(x*x - y*y) - (x*y + y*x)*(x*y + y*x))
    = 2 * ((x*x - y*y)*(x*x - y*y))
  zr [x, y]

theorem cn_mul (z w : Cx) : cn (cmul z w) = cn z * cn w := by
  obtain ⟨x, y⟩ := z; obtain ⟨u, v⟩ := w
  show (x*u - y*v)*(x*u - y*v) + (x*v + y*u)*(x*v + y*u) = (x*x + y*y)*(u*u + v*v)
  zr [x, y, u, v]
theorem cn_nn (z : Cx) : 0 ≤ cn z := nn_add (nn_sq _) (nn_sq _)

noncomputable def F4 (l : List Cx) : Cx :=
  (lsum (fun w => (csq (csq w)).1) l, lsum (fun w => (csq (csq w)).2) l)

theorem F4_norm : ∀ l : List Cx, 0 ≤ lsum (fun w => cn w * cn w) l ∧
    0 ≤ lsum (fun w => cn w * cn w) l * lsum (fun w => cn w * cn w) l - cn (F4 l)
  | [] => ⟨by decide, by decide⟩
  | w :: l => by
    obtain ⟨hN, h⟩ := F4_norm l
    show 0 ≤ cn w * cn w + lsum (fun w => cn w * cn w) l ∧
      0 ≤ (cn w * cn w + lsum (fun w => cn w * cn w) l) * (cn w * cn w + lsum (fun w => cn w * cn w) l)
        - (((csq (csq w)).1 + (F4 l).1) * ((csq (csq w)).1 + (F4 l).1)
          + ((csq (csq w)).2 + (F4 l).2) * ((csq (csq w)).2 + (F4 l).2))
    have h : 0 ≤ lsum (fun w => cn w * cn w) l * lsum (fun w => cn w * cn w) l
      - ((F4 l).1 * (F4 l).1 + (F4 l).2 * (F4 l).2) := h
    have hw : (csq (csq w)).1 * (csq (csq w)).1 + (csq (csq w)).2 * (csq (csq w)).2
        = (cn w * cn w) * (cn w * cn w) := by
      show cn (cmul (csq w) (csq w)) = _
      rw [cn_mul]; show cn (cmul w w) * cn (cmul w w) = _; rw [cn_mul]
    have hn : 0 ≤ cn w * cn w := nn_sq _
    generalize lsum (fun w => cn w * cn w) l = N at *
    generalize (F4 l).1 = A at *
    generalize (F4 l).2 = B at *
    generalize (csq (csq w)).1 = a at *
    generalize (csq (csq w)).2 = b at *
    generalize cn w * cn w = n at *
    refine ⟨nn_add hn hN, ?_⟩

    have hc : 0 ≤ n * N - (a * A + b * B) := by
      refine le_of_sq (nn_mul hn hN) (nn_eq (nn_add (nn_mul (nn_sq n) h) (nn_sq (a * B - b * A))) ?_)
      rw [← hw]
      have : (n*N)*(n*N) = (a*a + b*b) * (N*N) := by rw [hw]; zr [n, N]
      rw [this]; zr [a, b, A, B, N]
    refine nn_eq (nn_add h (nn_mul (nn_nat 2) hc)) ?_
    have : (n + N) * (n + N) = (a*a + b*b) + 2 * (n * N) + N * N := by rw [hw]; zr [n, N]
    rw [this]; show _ + 2 * _ = _; zr [a, b, A, B, n, N]

theorem re_sqrt_bound (l : List Cx) {R : Int} (h : R * R ≤ cn (F4 l)) :
    R + (F4 l).1 ≤ 2 * lsum (fun w => (csq w).1 * (csq w).1) l := by
  obtain ⟨hN, hF⟩ := F4_norm l
  have hs : ∀ l : List Cx, lsum (fun w => cn w * cn w) l + (F4 l).1
      = 2 * lsum (fun w => (csq w).1 * (csq w).1) l := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih =>
      show (cn w * cn w + lsum (fun w => cn w * cn w) l) + ((csq (csq w)).1 + (F4 l).1)
        = 2 * ((csq w).1 * (csq w).1 + lsum (fun w => (csq w).1 * (csq w).1) l)
      have hq := quartic_id w
      rw [ExactArithmetic.zadd_add_add_comm, hq, ih, ← ExactArithmetic.zmul_add]
  have hRN : 0 ≤ lsum (fun w => cn w * cn w) l - R :=
    le_of_sq hN (nn_eq (nn_add hF (nn_of_le h)) (by
      generalize lsum (fun w => cn w * cn w) l = N; generalize cn (F4 l) = K; zr [N, K, R]))
  refine le_of_nn (nn_eq hRN ?_)
  rw [← hs]
  generalize lsum (fun w => cn w * cn w) l = N; generalize (F4 l).1 = A
  zr [N, A, R]

theorem diff_sq_le {x y M : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : x ≤ M) (hyM : y ≤ M) :
    (x - y)^2 ≤ M^2 := by
  rw [pow2, pow2]
  refine le_of_nn (nn_eq (nn_mul (nn_add (nn_of_le hxM) hy) (nn_add (nn_of_le hyM) hx)) ?_)
  zr [x, y, M]

theorem sqrt_sum {r s : Int} (hr : 0 ≤ r) (hs : 0 ≤ s) : r^2 + s^2 ≤ (r + s)^2 := by
  rw [pow2, pow2, pow2]
  refine le_of_nn (nn_eq (nn_mul (nn_nat 2) (nn_mul hr hs)) ?_)
  show 2 * (r * s) = _; zr [r, s]

noncomputable def qz (a b c : Int) : Cx :=
  (a * (csq (1, 0)).1 + 2 * b * (cmul (1, 0) (0, 1)).1 + c * (csq (0, 1)).1,
   a * (csq (1, 0)).2 + 2 * b * (cmul (1, 0) (0, 1)).2 + c * (csq (0, 1)).2)

theorem psd_shift (a b c l : Int) : qz (a - l) b (c - l) = qz a b c := by
  have h1 : (a - l) * 1 + 2 * b * 0 + (c - l) * (-1) = a * 1 + 2 * b * 0 + c * (-1) := by zr [a, b, c, l]
  have h2 : (a - l) * 0 + 2 * b * 1 + (c - l) * 0 = a * 0 + 2 * b * 1 + c * 0 := by zr [a, b, c, l]
  show ((a - l) * 1 + 2 * b * 0 + (c - l) * (-1), (a - l) * 0 + 2 * b * 1 + (c - l) * 0)
    = (a * 1 + 2 * b * 0 + c * (-1), a * 0 + 2 * b * 1 + c * 0)
  rw [h1, h2]

end Octic
