import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.CoulombSO6BoundaryMoments
open scoped BigOperators
abbrev F := Fin 6
abbrev W (I:Type*) := I → F
variable {I:Type*} [Fintype I] [DecidableEq I]
def zeroRow : W I := fun _=>0
def delta (w:W I) (x:W I) : ℝ := if x=w then 1 else 0
def B : W I → ℝ := delta zeroRow
def sameOutside (s:I→I) (i:I) (x y:W I) : Prop := ∀ j, j≠i → j≠s i → x j=y j
noncomputable def density (s:I→I) (i:I) (x y:W I) : ℝ := by
  classical
  exact if sameOutside s i x y then
    2*(if x i=y i ∧ x (s i)=y (s i) then 1 else 0) -
    2*(if x i=y (s i) ∧ x (s i)=y i then 1 else 0) +
      (if x i=x (s i) ∧ y i=y (s i) then 1 else 0) else 0
noncomputable def H (s:I→I) (f:W I→ℝ) (x:W I) := ∑ i:I,∑ y:W I,density s i x y*f y
def spike (s:I→I) (i:I) (q:F) : W I := fun j=>if j=i ∨ j=s i then q else 0
@[simp] theorem spike_zero (s:I→I) (i:I) : spike s i 0=zeroRow := by funext j;simp [spike,zeroRow]
private theorem same_pair (s:I→I) (i:I) (w:W I) :
    w=spike s i (w i) ↔ sameOutside s i w zeroRow ∧ w i=w (s i) := by
  constructor
  · intro h
    constructor
    · intro j hj hk
      simpa [spike,zeroRow,hj,hk] using congrFun h j
    · simpa [spike] using (congrFun h (s i)).symm
  · rintro ⟨h1,h2⟩
    funext j
    by_cases h:j=i
    · subst j;simp [spike]
    by_cases k:j=s i
    · subst j;simpa [spike] using h2.symm
    · simpa [spike,h,k,zeroRow] using h1 j h k

theorem density_symmetric (s:I→I) (i:I) (x y:W I) : density s i x y=density s i y x := by
  classical
  have hO : sameOutside s i x y ↔ sameOutside s i y x := by
    constructor <;> intro h j h1 h2 <;> exact (h j h1 h2).symm
  have hI : (x i=y i ∧ x (s i)=y (s i)) ↔ (y i=x i ∧ y (s i)=x (s i)) := by simp [eq_comm]
  have hP : (x i=y (s i) ∧ x (s i)=y i) ↔ (y i=x (s i) ∧ y (s i)=x i) := by simp [eq_comm,and_comm]
  have hK : (x i=x (s i) ∧ y i=y (s i)) ↔ (y i=y (s i) ∧ x i=x (s i)) := and_comm
  simp only [density,hO,hI,hP,hK]
theorem actual_local_zero (s:I→I) (i:I) (x:W I) :
    density s i x zeroRow = ∑ q:F,delta (spike s i q) x := by
  classical
  rw [Finset.sum_eq_single (x i)]
  · simp only [delta,same_pair]
    simp only [density,zeroRow]
    by_cases ho:sameOutside s i x zeroRow
    · by_cases hp:x i=x (s i) <;> by_cases h : x i = 0 ∧ x (s i) = 0 <;> simp [ho,hp,h]
    · simp [ho]
  · intro q _ hq
    have hn:x≠spike s i q := by
      intro e
      exact hq (by simpa [spike] using (congrFun e i).symm)
    simp [delta,hn]
  · simp

theorem spike_nonzero (s:I→I) (i:I) (q:Fin 5) : spike s i q.succ≠zeroRow := by
  intro e
  have h:=congrFun e i
  simpa [spike,zeroRow] using h
theorem spike_injective (s:I→I) (h2:∀ i,s (s i)≠i) :
    Function.Injective (fun p:I×Fin 5=>spike s p.1 p.2.succ) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ eq
  change spike s i q.succ=spike s j r.succ at eq
  have hi:i=j ∨ i=s j := by
    by_contra hn
    have h:=congrFun eq i
    simpa [spike,hn] using h
  have hj:j=i ∨ j=s i := by
    by_contra hn
    have h:=congrFun eq j
    exact Fin.succ_ne_zero r (by simpa [spike,hn] using h.symm)
  have hij:i=j := by
    rcases hi with h|h
    · exact h
    rcases hj with k|k
    · exact k.symm
    exact False.elim (h2 j (by simpa [h] using k.symm))
  subst j
  have h:=congrFun eq i
  have hqr:q.succ=r.succ := by simpa [spike] using h
  have hqr':q=r:=Fin.succ_injective _ hqr
  subst r;rfl

noncomputable def exc (s:I→I) : W I→ℝ := ∑ p:I×Fin 5,delta (spike s p.1 p.2.succ)
theorem actual_action (s:I→I) :
    H s (B (I:=I)) = (Fintype.card I:ℝ) • B + exc s := by
  classical
  funext x
  have raw : H s (B (I:=I)) x = ∑ i:I,∑ q:F,delta (spike s i q) x := by
    unfold H
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (zeroRow (I:=I))]
    · simp [B,delta,actual_local_zero]
    · intro y _ hy;simp [B,delta,hy]
    · simp
  rw [raw]
  have hs : ∀ i:I,(∑ q:F,delta (spike s i q) x)=B x+∑ q:Fin 5,delta (spike s i q.succ) x := by
    intro i; rw [Fin.sum_univ_succ]; simp [B,spike_zero]
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,exc,Finset.sum_apply]
  rw [Fintype.sum_prod_type]

def dot (f g:W I→ℝ) : ℝ := ∑ x:W I,f x*g x
private theorem dot_sum_right {J:Type*} [Fintype J] (f:W I→ℝ) (g:J→W I→ℝ) :
    dot f (∑ j:J,g j)=∑ j:J,dot f (g j) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
private theorem dot_sum_left {J:Type*} [Fintype J] (f:J→W I→ℝ) (g:W I→ℝ) :
    dot (∑ j:J,f j) g=∑ j:J,dot (f j) g := by
  simp only [dot,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
private theorem delta_gram (x y:W I) : dot (delta x) (delta y) = if x=y then 1 else 0 := by
  classical
  unfold dot
  rw [Finset.sum_eq_single x]
  · simp [delta]
  · intro z _ h;simp [delta,h]
  · simp
theorem actual_norm (s:I→I) (h2:∀ i,s (s i)≠i) :
    dot (B (I:=I)) B=1 ∧ dot (B (I:=I)) (exc s)=0 ∧ dot (exc s) (exc s)=5*(Fintype.card I:ℝ) := by
  classical
  have hB : dot (B (I:=I)) B=1 := by simp [B,delta_gram]
  have hX : dot (B (I:=I)) (exc s)=0 := by
    unfold exc;rw [dot_sum_right]
    apply Finset.sum_eq_zero
    intro p _
    simp [B,delta_gram,Ne.symm (spike_nonzero s p.1 p.2)]
  refine ⟨hB,hX,?_⟩
  unfold exc
  rw [dot_sum_left]
  simp_rw [dot_sum_right,delta_gram,(spike_injective s h2).eq_iff]
  simp [Fintype.card_prod,mul_comm]
theorem actual_moments (s:I→I) (h2:∀ i,s (s i)≠i) :
    dot (B (I:=I)) (H s B)=Fintype.card I ∧
    dot (H s B-(Fintype.card I:ℝ) • B) (H s B-(Fintype.card I:ℝ) • B)=5*(Fintype.card I:ℝ) := by
  obtain ⟨hB,hX,hE⟩:=actual_norm s h2
  rw [actual_action]
  constructor
  · have hb : (∑ x:W I,B x*B x)=1 := hB
    have hx : (∑ x:W I,B x*exc s x)=0 := hX
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      show ∀a b c:ℝ,a*(b*c)=b*(a*c) from fun a b c=>by ring,←Finset.mul_sum,hb,hx,mul_one,add_zero]
  · simpa only [add_sub_cancel_left] using hE
def cyc (n:ℕ) (i:Fin (n+3)) : Fin (n+3) := i+1
theorem cyc_two (n:ℕ) (i:Fin (n+3)) : cyc n (cyc n i)≠i := by
  intro h
  have ha : (1:Fin (n+3))+1=0 := add_left_cancel (show i+(1+1)=i+0 by simpa [cyc,←add_assoc] using h)
  have hv:=congrArg Fin.val ha
  change (1%(n+3)+1%(n+3))%(n+3)=0 at hv
  rw [Nat.mod_eq_of_lt (show 1 < n+3 by omega)] at hv
  norm_num at hv
  rw [Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at hv
  omega
theorem actual_periodic (n:ℕ) :
    dot (B (I:=Fin (n+3))) (H (cyc n) B)=n+3 ∧
    dot (H (cyc n) B-((n+3:ℕ):ℝ) • B) (H (cyc n) B-((n+3:ℕ):ℝ) • B)=5*((n+3:ℕ):ℝ) := by
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using actual_moments (cyc n) (cyc_two n)
theorem spectral_concentration {J:Type*} [Fintype J] (p lam:J→ℝ) {N eps:ℝ}
    (hN : 0 < N) (he : 0 < eps) (hp:∀j,0≤p j)
    (hv:∑ j:J,p j*(lam j-N)^2=5*N) :
    (∑ j:J,if N*eps≤|lam j-N| then p j else 0) ≤ 5/(N*eps^2) := by
  have hc:0<N*eps^2:=mul_pos hN (sq_pos_of_pos he)
  have hi : ∀j:J,(N*eps)^2*(if N*eps≤|lam j-N| then p j else 0) ≤ p j*(lam j-N)^2 := by
    intro j
    split_ifs with h
    · have hs : (N*eps)^2≤(lam j-N)^2 := by nlinarith [sq_abs (lam j-N),abs_nonneg (lam j-N),mul_pos hN he]
      rw [mul_comm];exact mul_le_mul_of_nonneg_left hs (hp j)
    · simpa using mul_nonneg (hp j) (sq_nonneg (lam j-N))
  have Hs:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset J))=>hi j)
  rw [←Finset.mul_sum,hv] at Hs
  apply (le_div_iff₀ hc).2
  apply (mul_le_mul_iff_of_pos_left hN).mp
  calc
    _ = (N*eps)^2*(∑ j:J,if N*eps≤|lam j-N| then p j else 0) := by ring
    _ ≤ 5*N := Hs
    _ = _ := by ring
#print axioms actual_periodic
#print axioms spectral_concentration
end AdS5CFT4.Moduli.CoulombSO6BoundaryMoments
