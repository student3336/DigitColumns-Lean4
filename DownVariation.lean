import Std

/-! Down-variation of radix digits and the initial ranks of each level.
Digits are read from most to least significant. Columns are zero-based.
No Mathlib dependency. -/
namespace DigitColumns

/-- Add the last downward step to the variation of the prefix. -/
def dv (b x : Nat) : Nat :=
  if _h : 0 < x ∧ 2 ≤ b then
    dv b (x / b) + (x / b % b - x % b)
  else 0
termination_by x
decreasing_by exact Nat.div_lt_self _h.1 _h.2

@[simp] theorem dv_zero (b : Nat) : dv b 0 = 0 := by rw [dv]; simp

/-- Number of positive row members strictly below x. -/
def rank (b n : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => rank b n x + if 0 < x ∧ dv b x = n then 1 else 0

def Entry (b n k x : Nat) : Prop := 0 < x ∧ dv b x = n ∧ rank b n x = k

/-- Every level-n hit before the cut ends in zero, and no higher level occurs. -/
def Safe (b n t : Nat) : Prop :=
  ∀ x < t, dv b x ≤ n ∧ (dv b x = n → x % b = 0)

def block (b x : Nat) := b * (b * x)
def liftRow (b x : Nat) := b * (b * x + (b - 1))

variable {b n k t x y : Nat}

theorem rank_mono (h : x ≤ y) : rank b n x ≤ rank b n y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; omega

theorem rank_flat (h : x ≤ y) (miss : ∀ z, x ≤ z → z < y → dv b z ≠ n) :
    rank b n x = rank b n y := by
  induction h with
  | refl => rfl
  | @step a h ih =>
    rw [rank, if_neg (fun p => miss a h (by omega) p.2), Nat.add_zero]
    exact ih (fun z hz hz' => miss z hz (by omega))

theorem pick_rank (h : k < rank b n t) : ∃ x < t, Entry b n k x := by
  induction t with
  | zero => simp [rank] at h
  | succ t ih =>
    by_cases a : k < rank b n t
    · obtain ⟨x, hx, e⟩ := ih a
      exact ⟨x, by omega, e⟩
    rw [rank] at h
    split at h
    · next p => exact ⟨t, by omega, p.1, p.2, by omega⟩
    · omega

theorem unique_entry (ex : Entry b n k x) (ey : Entry b n k y) : x = y := by
  have ltRank : ∀ u v, Entry b n k u → Entry b n k v → u < v → False := by
    intro u v eu ev h
    have a := rank_mono (b := b) (n := n) (x := u+1) (y := v) h
    rw [rank, if_pos ⟨eu.1, eu.2.1⟩, eu.2.2, ev.2.2] at a
    omega
  exact Nat.le_antisymm (Nat.le_of_not_lt (ltRank y x ey ex))
    (Nat.le_of_not_lt (ltRank x y ex ey))

theorem first_where (P : Nat → Prop) (h : ∃ x, P x) : ∃ t, P t ∧ ∀ y < t, ¬P y := by
  classical
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases p : ∃ y < x, P y
    · obtain ⟨y,lt,py⟩ := p
      exact ih y lt py
    exact ⟨x,hx,fun y hy py => p ⟨y,hy,py⟩⟩

section Base
variable (hb : 2 ≤ b)
include hb

theorem step (x : Nat) : dv b x = dv b (x / b) + (x / b % b - x % b) := by
  by_cases hx : x = 0
  · subst x; simp
  rw [dv, dif_pos ⟨by omega,hb⟩]

theorem append (x : Nat) {d : Nat} (hd : d < b) :
    dv b (b*x+d) = dv b x + (x % b - d) := by
  rw [step hb, Nat.mul_add_div (by omega : b > 0), Nat.div_eq_of_lt hd,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

theorem two (x : Nat) :
    dv b x = dv b (x / b / b) + (x / b / b % b - x / b % b) + (x / b % b - x % b) := by
  rw [step hb x, step hb (x/b)]

theorem front (x : Nat) {d : Nat} (hd : d < b) :
    dv b (b * (b*x+d)) = dv b x + (x % b - d) + d := by
  have h := append hb (b*x+d) (d := 0) (by omega)
  rw [Nat.add_zero, Nat.sub_zero, append hb x hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at h
  exact h

theorem lift_value (x : Nat) : dv b (liftRow b x) = dv b x + (b-1) := by
  unfold liftRow
  rw [front hb x (by omega)]
  have := Nat.mod_lt x (by omega : b > 0)
  omega

theorem above (n : Nat) : ∃ x, n < dv b x := by
  induction n with
  | zero => exact ⟨liftRow b 0, by rw [lift_value hb, dv_zero]; omega⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨liftRow b x, by rw [lift_value hb]; omega⟩

theorem block_div {z p : Nat} : z / b / b < p ↔ z < block b p := by
  have pos : 0 < b := by omega
  rw [Nat.div_lt_iff_lt_mul pos, Nat.div_lt_iff_lt_mul pos, block,
      Nat.mul_comm p b, Nat.mul_comm (b*p) b]

theorem lift_bounds (p : Nat) :
    block b p ≤ liftRow b p ∧ liftRow b p < block b (p+1) := by
  unfold block liftRow
  rw [Nat.mul_succ]
  exact ⟨Nat.mul_le_mul_left b (by omega), Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩

/-- Each complete block before the cutoff contains exactly the expected lift,
or is empty. The two appended digits are forced at equality. -/
theorem classify (_hn : 0 < n) (s : Safe b n t) {z : Nat} (hz : z < block b t) :
    dv b z ≤ n + (b-1) ∧
    (dv b z = n + (b-1) → dv b (z/b/b) = n ∧ z = liftRow b (z/b/b) ∧ z%b = 0) := by
  obtain ⟨h,he⟩ := s _ ((block_div hb).mpr hz)
  have r := Nat.mod_lt (z/b/b) (by omega : b > 0)
  have a := Nat.mod_lt (z/b) (by omega : b > 0)
  have f := two hb z
  refine ⟨by omega, fun eq => ?_⟩
  have hit : dv b (z/b/b) = n := by omega
  have := he hit
  have ha : z/b%b = b-1 := by omega
  have hc : z%b = 0 := by omega
  refine ⟨hit, ?_, hc⟩
  have e := Nat.div_add_mod z b
  have g := Nat.div_add_mod (z/b) b
  rw [hc,Nat.add_zero] at e
  rw [ha] at g
  unfold liftRow
  exact e.symm.trans (congrArg (b * ·) g.symm)

theorem at_block (hn : 0 < n) (s : Safe b n t) (z : Nat)
    (lo : block b t ≤ z) (hi : z < block b (t+1))
    (h : dv b t ≤ n ∧ (dv b t = n → t % b = 0))
    (eq : dv b z = n+(b-1)) : dv b t = n ∧ z = liftRow b t := by
  have st : Safe b n (t+1) := by
    intro p hp
    by_cases a : p = t
    · exact a.symm ▸ h
    exact s p (by omega)
  have a := (block_div hb).mpr hi
  have c : ¬ z/b/b < t := fun lt => Nat.not_lt_of_ge lo ((block_div hb).mp lt)
  have e : z/b/b = t := by omega
  have u := (classify hb hn st hi).2 eq
  rw [e] at u
  exact ⟨u.1,u.2.1⟩

theorem transfer (hn : 0 < n) (s : Safe b n t) :
    rank b (n+(b-1)) (block b t) = rank b n t := by
  induction t with
  | zero => simp [block, rank]
  | succ t ih =>
    have st : Safe b n t := fun z h => s z (by omega)
    have ht := s t (by omega)
    have spec := fun z lo hi => at_block hb hn st z lo hi ht
    obtain ⟨lo,hi⟩ := lift_bounds hb t
    change _ = rank b n t + (if 0 < t ∧ dv b t = n then 1 else 0)
    rw [← ih st]
    split
    · next hit =>
      have h1 := rank_flat (b := b) (n := n+(b-1)) lo
        (fun z hz hz' eq => (Nat.ne_of_lt hz') (spec z hz (by omega) eq).2)
      have h2 := rank_flat (b := b) (n := n+(b-1)) (x := liftRow b t + 1)
        (y := block b (t+1)) hi (by
          intro z hz hz' eq
          have := (spec z (by omega) hz' eq).2
          omega)
      have pos : 0 < liftRow b t := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b*t+(b-1))
      rw [← h2,rank,if_pos ⟨pos,by rw [lift_value hb,hit.2]⟩,h1]
    · next miss =>
      rw [Nat.add_zero]
      exact (rank_flat (by omega) (by
        intro z hz hz' eq
        have a := (spec z hz hz' eq).1
        have p : t ≠ 0 := by intro et; rw [et,dv_zero] at a; omega
        exact miss ⟨by omega,a⟩)).symm

theorem carry_entry (hn : 0 < n) (s : Safe b n t) (hx : x < t) (e : Entry b n k x) :
    Entry b (n+(b-1)) k (liftRow b x) := by
  have sx : Safe b n x := fun z hz => s z (by omega)
  obtain ⟨lo,hi⟩ := lift_bounds hb x
  refine ⟨Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b*x+(b-1)),
    by rw [lift_value hb,e.2.1], ?_⟩
  rw [← rank_flat lo (n := n+(b-1)) (b := b) (by
    intro z hz hz' eq
    exact (Nat.ne_of_lt hz') (at_block hb hn sx z hz (by omega) (s x hx) eq).2),
    transfer hb hn sx,e.2.2]

/-- A new record is attained at a zero digit and exceeds the old bound by at most one. -/
theorem record_step (hn : 0 < n) (prior : ∀ z < t, dv b z ≤ n)
    (ht : n < dv b t) : dv b t = n+1 ∧ t%b = 0 := by
  have tp : 0 < t := by
    apply Classical.byContradiction; intro h
    have et : t = 0 := by omega
    rw [et,dv_zero] at ht
    omega
  have h := step hb t
  have e := Nat.div_add_mod t b
  have z : t%b = 0 := by
    apply Classical.byContradiction; intro bad
    have q := prior (b*(t/b)+0) (by omega)
    rw [append hb _ (by omega)] at q
    omega
  have p := prior (t/b) (Nat.div_lt_self tp hb)
  have a := Nat.div_add_mod (t/b) b
  have d := Nat.mod_lt (t/b) (by omega : b > 0)
  have big : 0 < t/b%b := by omega
  have lt : b * (t/b/b) + (t/b%b-1) < t/b := by omega
  have small := Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < b)
  have q := prior (b * (b*(t/b/b) + (t/b%b-1))) (by omega)
  rw [front hb _ (by omega)] at q
  have u := step hb (t/b)
  exact ⟨by omega,z⟩

theorem initial (hn : 0 < n) : ∃ t, Safe b n t ∧ 0 < rank b n t := by
  obtain ⟨t,hit,low⟩ := first_where (fun x => n ≤ dv b x) (by
    obtain ⟨x,h⟩ := above hb n
    exact ⟨x,Nat.le_of_lt h⟩)
  have tp : 0 < t := by
    apply Classical.byContradiction; intro h
    have et : t = 0 := by omega
    rw [et,dv_zero] at hit
    omega
  have h := step hb t
  have e := Nat.div_add_mod t b
  have z : t%b = 0 := by
    apply Classical.byContradiction; intro bad
    have q := low (b*(t/b)+0) (by omega)
    rw [append hb _ (by omega)] at q
    omega
  have v : dv b t = n := by
    apply Classical.byContradiction; intro ne
    have a := Nat.div_add_mod (t/b) b
    have d := Nat.mod_lt (t/b) (by omega : b > 0)
    have p := low (t/b) (Nat.div_lt_self tp hb)
    have lt : b * (t/b/b) + (t/b%b-1) < t/b := by omega
    have small := Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < b)
    have q := low (b * (b*(t/b/b) + (t/b%b-1))) (by omega)
    rw [front hb _ (by omega)] at q
    have u := step hb (t/b)
    omega
  refine ⟨t+1, ?_, by rw [rank, if_pos ⟨tp,v⟩]; omega⟩
  intro x hx
  by_cases a : x = t
  · subst x; exact ⟨by omega,fun _ => z⟩
  have := low x (by omega)
  omega

/-- The next block supplies at least one additional usable row member. -/
theorem grow (hn : 0 < n) (s : Safe b n t)
    (bad : ¬ (dv b t ≤ n ∧ (dv b t = n → t%b = 0))) :
    ∃ u, Safe b (n+(b-1)) u ∧ rank b n t < rank b (n+(b-1)) u := by
  have tp : t ≠ 0 := by
    intro e
    subst t
    simp at bad
  have base := Nat.mod_lt t (by omega : b > 0)
  have choice : ∃ d < b, dv b (b * (b*t+d)) = n+(b-1) ∧
      ∀ a < d, dv b t + (t%b-a) + a < n+(b-1) := by
    by_cases high : n < dv b t
    · obtain ⟨val,last⟩ := record_step hb hn (fun z h => (s z h).1) high
      refine ⟨b-2,by omega,?_,by intro a ha; omega⟩
      rw [front hb _ (by omega)]
      omega
    have eq : dv b t = n := by omega
    by_cases h : t%b = b-1
    · refine ⟨0,by omega,?_,by intro a ha; omega⟩
      rw [front hb _ (by omega)]
      omega
    exact ⟨b-1,by omega,(lift_value hb t).trans (by rw [eq]),by intro a ha; omega⟩
  obtain ⟨d,hd,val,low⟩ := choice
  let y := b * (b*t+d)
  have lo : block b t ≤ y := Nat.mul_le_mul_left b (Nat.le_add_right _ _)
  have hi : y < block b (t+1) := by
    unfold y block
    rw [Nat.mul_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have pos : 0 < y := Nat.mul_pos (by omega : 0 < b)
    (Nat.add_pos_left (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < t)) _)
  refine ⟨y+1,?_,?_⟩
  · intro z hz
    by_cases e : z = y
    · subst z
      exact ⟨Nat.le_of_eq val,fun _ => Nat.mul_mod_right _ _⟩
    by_cases lt : z < block b t
    · have u := classify hb hn s lt
      exact ⟨u.1,fun eq => (u.2 eq).2.2⟩
    have left : ¬ z/b/b < t := fun h => lt ((block_div hb).mp h)
    have right := (block_div hb (z := z) (p := t+1)).mpr (by omega)
    have same : z/b/b = t := by omega
    have small : z/b < b*t+d := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), Nat.mul_comm (b*t+d) b]
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hz) e
    have g := Nat.div_add_mod (z/b) b
    have f := two hb z
    rw [same] at g f
    have := low (z/b%b) (by omega)
    omega
  · have a := rank_mono (b := b) (n := n+(b-1)) lo
    rw [transfer hb hn s] at a
    rw [rank,if_pos ⟨pos,val⟩]
    omega

theorem boost (hn : 0 < n) (s : Safe b n t) :
    ∃ u, Safe b (n+(b-1)) u ∧ rank b n t < rank b (n+(b-1)) u := by
  let P := fun x => ¬ (dv b x ≤ n ∧ (dv b x = n → x%b = 0))
  obtain ⟨v,hv⟩ := above hb n
  obtain ⟨w,hw,minw⟩ := first_where P ⟨v,fun h => (Nat.not_le_of_gt hv) h.1⟩
  have sw : Safe b n w := fun z hz => Classical.byContradiction (minw z hz)
  have le : t ≤ w := Nat.le_of_not_lt (fun lt => hw (s w lt))
  obtain ⟨u,su,h⟩ := grow hb hn sw hw
  exact ⟨u,su,Nat.lt_of_le_of_lt (rank_mono le) h⟩

/-- Row b-1 already starts with at least two usable members. -/
theorem double_start :
    ∃ t, Safe b (b-1) t ∧ 1 < rank b (b-1) t := by
  let x := b*(b-1)
  let y := b*x
  have xp : 0 < x := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b-1)
  have xy : x < y := by
    have h := Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) xp
    rwa [Nat.one_mul] at h
  have vx : dv b x = b-1 := by simpa [liftRow,x] using lift_value hb 0
  have vy : dv b y = b-1 := by
    have h := append hb x (d := 0) (by omega)
    rw [Nat.add_zero,vx,show x%b = 0 from Nat.mul_mod_right _ _] at h
    simpa using h
  refine ⟨y+1, ?_, ?_⟩
  · intro z hz
    by_cases eq : z = y
    · subst z; exact ⟨Nat.le_of_eq vy,fun _ => Nat.mul_mod_right _ _⟩
    have a := (block_div hb (z := z) (p := b-1)).mpr
      (show z < y from by omega)
    have e := step hb (z/b/b)
    rw [Nat.div_eq_of_lt (by omega : z/b/b < b),dv_zero] at e
    have f := two hb z
    have r := Nat.mod_lt (z/b) (by omega : b > 0)
    have m := Nat.mod_eq_of_lt (by omega : z/b/b < b)
    simp only [Nat.zero_mod,Nat.zero_sub,Nat.add_zero] at e
    omega
  · have h := rank_mono (b := b) (n := b-1) (x := x+1) (y := y) xy
    rw [rank,if_pos ⟨xp,vx⟩] at h
    rw [rank,if_pos ⟨by omega,vy⟩]
    omega

theorem enough (k n : Nat) (hn : 0 < n) (bound : k*(b-1) ≤ n) :
    ∃ t, Safe b n t ∧ k < rank b n t := by
  induction k generalizing n with
  | zero => exact initial hb hn
  | succ k ih =>
    rw [Nat.succ_mul] at bound
    by_cases h : n = b-1
    · have k0 : k = 0 := by
        apply Classical.byContradiction; intro ne
        have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < b-1)
        omega
      subst k
      rw [h]
      exact double_start hb
    obtain ⟨t,s,r⟩ := ih (n-(b-1)) (by omega) (by omega)
    obtain ⟨u,su,p⟩ := boost hb (by omega) s
    rw [Nat.sub_add_cancel (by omega : b-1 ≤ n)] at su p
    exact ⟨u,su,by omega⟩

/-- Every row, including zero, has an entry of every finite rank. -/
theorem exists_entry (n k : Nat) : ∃ x, Entry b n k x := by
  have start : ∃ x, 0 < x ∧ dv b x = n := by
    by_cases h : n = 0
    · exact ⟨1,by omega,by rw [step hb, Nat.div_eq_of_lt (by omega : 1 < b),dv_zero]; simp [h]⟩
    obtain ⟨t,_,r⟩ := initial hb (by omega : 0 < n)
    obtain ⟨x,_,e⟩ := pick_rank r
    exact ⟨x,e.1,e.2.1⟩
  have many : ∀ j, ∃ x, 0 < x ∧ dv b x = n ∧ j ≤ rank b n x := by
    intro j
    induction j with
    | zero =>
      obtain ⟨x,p,v⟩ := start
      exact ⟨x,p,v,Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨x,p,v,r⟩ := ih
      have h := Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) p
      rw [Nat.one_mul] at h
      have a := rank_mono (b := b) (n := n) (x := x+1) (y := b*x+x%b) (by omega)
      rw [rank,if_pos ⟨p,v⟩] at a
      exact ⟨b*x+x%b,by omega,by rw [append hb x (Nat.mod_lt x (by omega)),v]; simp,by omega⟩
  obtain ⟨t,_,_,r⟩ := many (k+1)
  obtain ⟨x,_,e⟩ := pick_rank (k := k) r
  exact ⟨x,e⟩

/-- Universal column law. The hypothesis k is a zero-based column number. -/
theorem column_law (hn : 0 < n) (bound : k*(b-1) ≤ n)
    (ex : Entry b n k x) (ey : Entry b (n+(b-1)) k y) :
    y = b*b*x + b*(b-1) := by
  obtain ⟨t,s,r⟩ := enough hb k n hn bound
  obtain ⟨u,hu,eu⟩ := pick_rank r
  have eq := unique_entry ex eu
  subst u
  rw [unique_entry ey (carry_entry hb hn s hu ex),liftRow,Nat.mul_add,Nat.mul_assoc]

theorem recurrence (c : Nat → Nat) (hc : ∀ r, Entry b r k (c r))
    (hn : 0 < n) (bound : k*(b-1) ≤ n) :
    c (n+1+(b-1)) + b*b*c n = c (n+(b-1)) + b*b*c (n+1) := by
  rw [column_law hb (by omega : 0 < n+1) (by omega : k*(b-1) ≤ n+1) (hc (n+1))
    (hc (n+1+(b-1))),column_law hb hn bound (hc n) (hc (n+(b-1)))]
  omega

/-! Sharpness for all b ≥ 3. The first value t of the next level
bounds an explicit initial segment. We count exactly up to this moving cut. -/

def Cut (b n k t : Nat) : Prop :=
  Safe b n t ∧ dv b t = n+1 ∧ t%b = 0 ∧ rank b n t = k

omit hb in
theorem one_between {l m r : Nat} (lo : l ≤ m) (hi : m < r)
    (p : 0 < m) (v : dv b m = n)
    (only : ∀ z, l ≤ z → z < r → dv b z = n → z = m) :
    rank b n m = rank b n l ∧ rank b n r = rank b n l + 1 := by
  have left := rank_flat (b := b) (n := n) lo
    (fun z a c e => Nat.ne_of_lt c (only z a (by omega) e))
  have right := rank_flat (b := b) (n := n) (x := m+1) (y := r) hi (by
    intro z a c e
    have := only z (by omega) c e
    omega)
  exact ⟨left.symm,by rw [← right,rank,if_pos ⟨p,v⟩,left]⟩

theorem cut_base (hb3 : 3 ≤ b) : Cut b (b-2) 1 (b*(b-1)) := by
  let m := b*(b-2)
  let r := b*(b-1)
  have p : 0 < m := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b-2)
  have lt : m < r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have v : dv b m = b-2 := by simpa [m] using front hb 0 (d := b-2) (by omega)
  have info : ∀ z < r, dv b z ≤ b-2 ∧ (dv b z = b-2 → z = m ∧ z%b = 0) := by
    intro z hz
    have a : z/b < b-1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
      (by rw [Nat.mul_comm (b-1) b]; exact hz)
    have f := two hb z
    rw [Nat.div_eq_of_lt (by omega : z/b < b),dv_zero,Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : z/b < b),Nat.zero_sub] at f
    refine ⟨by omega,fun eq => ?_⟩
    have e := Nat.div_add_mod z b
    have w : z/b = b-2 := by omega
    rw [w] at e
    unfold m
    omega
  have count := one_between (Nat.zero_le _) lt p v (fun z _ c e => ((info z c).2 e).1)
  refine ⟨fun z hz => ⟨(info z hz).1,fun e => ((info z hz).2 e).2⟩, ?_,
    Nat.mul_mod_right _ _,count.2⟩
  have h : dv b (b*(b-1)) = b-1 := by simpa [liftRow] using lift_value hb 0
  omega

theorem cut_step (hb3 : 3 ≤ b) (hn : 0 < n) (ct : Cut b n k t) :
    Cut b (n+(b-1)) (k+1) (liftRow b t) ∧
    ∃ z < liftRow b t, Entry b (n+(b-1)) k z := by
  obtain ⟨s,ht,last,r⟩ := ct
  let m := b * (b*t + (b-2))
  have v : dv b m = n+(b-1) := by
    unfold m
    rw [front hb _ (by omega),ht,last]
    omega
  have p : 0 < m := by
    apply Classical.byContradiction; intro h
    have e : m = 0 := by omega
    rw [e,dv_zero] at v
    omega
  have lo : block b t ≤ m := Nat.mul_le_mul_left b (Nat.le_add_right _ _)
  have lt : m < liftRow b t := by
    unfold liftRow m
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have info : ∀ z, block b t ≤ z → z < liftRow b t →
      dv b z ≤ n+(b-1) ∧ (dv b z = n+(b-1) → z = m ∧ z%b = 0) := by
    intro z l h
    have left : ¬ z/b/b < t := fun a => Nat.not_lt_of_ge l ((block_div hb).mp a)
    have right := (block_div hb (z := z) (p := t+1)).mpr
      (Nat.lt_trans h (lift_bounds hb t).2)
    have same : z/b/b = t := by omega
    have small : z/b < b*t+(b-1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), Nat.mul_comm (b*t+(b-1)) b]
      exact h
    have g := Nat.div_add_mod (z/b) b
    have f := two hb z
    rw [same] at g f
    refine ⟨by omega,fun e => ?_⟩
    have a : z/b = b*t+(b-2) := by omega
    have c : z%b = 0 := by omega
    have u := Nat.div_add_mod z b
    rw [a,c,Nat.add_zero] at u
    exact ⟨u.symm,c⟩
  have count := one_between lo lt p v (fun z a c e => ((info z a c).2 e).1)
  rw [transfer hb hn s,r] at count
  refine ⟨⟨?_,by rw [lift_value hb,ht]; omega, Nat.mul_mod_right _ _, count.2⟩,
    m,lt,p,v,count.1⟩
  intro z hz
  by_cases h : z < block b t
  · have u := classify hb hn s h
    exact ⟨u.1,fun e => (u.2 e).2.2⟩
  have a := info z (by omega) hz
  exact ⟨a.1,fun e => (a.2 e).2⟩

theorem cut_exists (hb3 : 3 ≤ b) (hk : 0 < k) :
    ∃ t, Cut b (k*(b-1)-1) k t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k = 0
    · subst k
      rw [Nat.one_mul,show b-1-1 = b-2 by omega]
      exact ⟨_,cut_base hb hb3⟩
    obtain ⟨t,ct⟩ := ih (by omega)
    have pos := Nat.mul_le_mul_right (b-1) (by omega : 1 ≤ k)
    rw [Nat.one_mul] at pos
    rw [Nat.succ_mul,show k*(b-1)+(b-1)-1 = k*(b-1)-1+(b-1) by omega]
    exact ⟨_,(cut_step hb hb3 (by omega) ct).1⟩

/-- For b ≥ 3 and k ≥ 1 the affine law fails exactly one step before
its guaranteed onset. No smaller uniform starting row works. -/
theorem sharp (hb3 : 3 ≤ b) (hk : 0 < k) (edge : n+1 = k*(b-1))
    (ex : Entry b n k x) (ey : Entry b (n+(b-1)) k y) :
    y < b*b*x + b*(b-1) := by
  obtain ⟨t,ct⟩ := cut_exists hb hb3 hk
  rw [← edge,Nat.add_sub_cancel] at ct
  have pos := Nat.mul_le_mul_right (b-1) hk
  rw [Nat.one_mul] at pos
  obtain ⟨z,lt,ez⟩ := (cut_step hb hb3 (by omega) ct).2
  have tx : t ≤ x := by
    apply Nat.le_of_not_lt
    intro h
    have a := rank_mono (b := b) (n := n) (x := x+1) (y := t) h
    rw [rank,if_pos ⟨ex.1,ex.2.1⟩,ex.2.2,ct.2.2.2] at a
    omega
  rw [unique_entry ey ez,Nat.mul_assoc b b x,← Nat.mul_add]
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left b
    (Nat.add_le_add_right (Nat.mul_le_mul_left b tx) (b-1)))

/-- The homogeneous recurrence itself fails at the preceding row too. -/
theorem recurrence_sharp (hb3 : 3 ≤ b) (hk : 0 < k) (edge : n+1 = k*(b-1))
    (c : Nat → Nat) (hc : ∀ r, Entry b r k (c r)) :
    c (n+(b-1)) + b*b*c (n+1) < c (n+1+(b-1)) + b*b*c n := by
  have a := sharp hb hb3 hk edge (hc n) (hc (n+(b-1)))
  have p := column_law hb (by omega : 0 < n+1) (Nat.le_of_eq edge.symm)
    (hc (n+1)) (hc (n+1+(b-1)))
  omega

/-- A unique entry at each row gives a column indexed on all natural numbers. -/
theorem column_exists (k : Nat) : ∃ c : Nat → Nat, ∀ r, Entry b r k (c r) := by
  exact ⟨fun r => Classical.choose (exists_entry hb r k),
    fun r => Classical.choose_spec (exists_entry hb r k)⟩

end Base
#print axioms exists_entry
#print axioms unique_entry
#print axioms column_law
#print axioms recurrence
#print axioms sharp
#print axioms recurrence_sharp
#print axioms column_exists
end DigitColumns

