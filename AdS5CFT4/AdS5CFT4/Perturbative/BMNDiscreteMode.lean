import AdS5CFT4.Perturbative.BMNCyclicTrace

/-! # Exact zero total momentum two-impurity mode for every J

The path is the separation r=0,...,J of two impurities in a *cyclic trace*, not
an independent auxiliary chain. Each endpoint carries the collision coefficient
derived for the actual matrix polynomials. Summation by parts is what turns the
scalar recurrence into a linear combination of the physical operators. -/
namespace AdS5CFT4.Perturbative.BMN
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The path Laplacian with the reflecting endpoint given by contact of the impurities. -/
def pathH {S : Type*} [CommRing S] (J : ℕ) (v : ℕ → S) (r : ℕ) : S :=
  (if r=0 then 0 else 2*(v r-v (r-1))) +
  (if r<J then 2*(v r-v (r+1)) else 0)

theorem path_frame (J r : ℕ) (hr : r≤J) :
    (planarH (twoWord r (J-r)) : Pol ι R) = pathH J (fun k => two k (J-k)) r := by
  cases r with
  | zero =>
    cases J with
    | zero => simp [twoWord,zs,planarH,bonds,cuts,nextBond,pathH]
    | succ s =>
      simp [pathH,collision_recurrence]
      ring
  | succ r =>
    rcases (Nat.eq_or_lt_of_le hr) with h|h
    · subst J
      rw [Nat.sub_self,collision_reverse]
      simp [pathH,two_flip (r+1) 0,two_flip r 1]
      ring
    · obtain ⟨s,hs⟩ : ∃ s, J = r+s+2 := ⟨J-(r+2),by omega⟩
      subst J
      have h₁ : r+s+2-(r+1)=s+1 := by omega
      have h₂ : r+s+2-r=s+2 := by omega
      have h₃ : r+s+2-(r+2)=s := by omega
      rw [h₁,bulk_recurrence]
      simp [pathH,h₁,h₂,h₃,h]
      ring

/-- Exact summation by parts, with endpoints included. -/
theorem path_energy {S : Type*} [CommRing S] (J : ℕ) (f v : ℕ → S) :
    ∑ r ∈ Finset.range (J+1), f r * pathH J v r =
      ∑ r ∈ Finset.range J, 2*(f r-f (r+1))*(v r-v (r+1)) := by
  simp only [pathH,mul_add,Finset.sum_add_distrib]
  have L : (∑ i ∈ Finset.range (J+1), f i * (if i=0 then 0 else 2*(v i-v (i-1)))) =
      ∑ k ∈ Finset.range J, f (k+1)*(2*(v (k+1)-v k)) := by
    rw [Finset.sum_range_succ']
    simp
  have T : (∑ i ∈ Finset.range (J+1), f i * (if i<J then 2*(v i-v (i+1)) else 0)) =
      ∑ k ∈ Finset.range J, f k*(2*(v k-v (k+1))) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro k h
    rw [if_pos (Finset.mem_range.mp h)]
  rw [L,T,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem path_transpose {S : Type*} [CommRing S] (J : ℕ) (f v : ℕ → S) :
    ∑ r ∈ Finset.range (J+1), f r * pathH J v r =
      ∑ r ∈ Finset.range (J+1), v r * pathH J f r := by
  rw [path_energy,path_energy]
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def phase (z : ℂ) (r : ℤ) : ℂ := z^r + z^(-r-1)
noncomputable def energy (z : ℂ) : ℂ := 4-2*(z+z⁻¹)

theorem lattice_wave (z : ℂ) (hz : z≠0) (k : ℤ) :
    2*(phase z k-phase z (k-1)) + 2*(phase z k-phase z (k+1)) =
      energy z * phase z k := by
  have ha : -(k-1)-1 = (-k-1)+1 := by omega
  have hb : -(k+1)-1 = (-k-1)-1 := by omega
  simp only [phase,energy,ha,hb,zpow_sub₀ hz,zpow_add₀ hz,zpow_one]
  field_simp [hz]
  ring

theorem wave_period (L : ℕ) (z : ℂ) (hz : z≠0) (hp : z^L=1) (k : ℤ) :
    phase z (k+L) = phase z k := by
  have h : -(k+(L:ℤ))-1 = (-k-1)-L := by omega
  simp [phase,h,zpow_add₀ hz,zpow_sub₀ hz,hp]

theorem wave_neumann (J : ℕ) (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) :
    phase z (-1)=phase z 0 ∧ phase z ((J:ℤ)+1)=phase z J := by
  have a : phase z (-1)=phase z 0 := by norm_num [phase,add_comm]
  have b := wave_period (J+1) z hz hp 0
  have c := wave_period (J+1) z hz hp (-1)
  push_cast at b c
  constructor
  · exact a
  · rw [show (J:ℤ)+1=0+((J:ℤ)+1) by omega,b,
      show (J:ℤ) = (-1)+((J:ℤ)+1) by omega,c,a]

theorem path_wave (J r : ℕ) (hr : r≤J) (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) :
    pathH J (fun k => phase z k) r = energy z * phase z r := by
  rw [←lattice_wave z hz]
  obtain ⟨ha,hb⟩ := wave_neumann J z hz hp
  unfold pathH
  congr 1
  · by_cases h : r=0
    · subst r
      simp [ha]
    · have e : ((r-1:ℕ):ℤ)=(r:ℤ)-1 := by omega
      simp [h,e]
  · by_cases h : r<J
    · simp [h]
    · have : r=J := by omega
      subst r
      simp [hb]

/-- Actual (evaluated) gauge trace mode; repeated equal words at r,J-r correctly
both carry their weights. No independent-trace-basis assumption at finite N. -/
noncomputable def mode (J : ℕ) (z : ℂ) : Pol ι ℂ :=
  ∑ r ∈ Finset.range (J+1), MvPolynomial.C (phase z r) * two r (J-r)

theorem planar_eigenmode (J : ℕ) (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) :
    (∑ r ∈ Finset.range (J+1), (MvPolynomial.C (phase z r) : Pol ι ℂ) * planarH (twoWord r (J-r))) =
      MvPolynomial.C (energy z) * mode J z := by
  let f (k : ℕ) : Pol ι ℂ := MvPolynomial.C (phase z k)
  let v (k : ℕ) : Pol ι ℂ := two k (J-k)
  calc
    _ = ∑ r ∈ Finset.range (J+1), f r * pathH J v r := by
      apply Finset.sum_congr rfl
      intro r h
      rw [path_frame J r (by have := Finset.mem_range.mp h; omega)]
    _ = ∑ r ∈ Finset.range (J+1), v r * pathH J f r := path_transpose _ _ _
    _ = _ := by
      rw [mode,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r h
      have hh : r≤J := by have := Finset.mem_range.mp h;omega
      have e := congrArg (MvPolynomial.C (σ:=Coord ι)) (path_wave J r hh z hz hp)
      simp only [pathH, map_add, apply_ite MvPolynomial.C, map_zero, map_mul, map_sub, map_ofNat] at e
      change _ * pathH J f r = _
      unfold pathH f
      rw [e]
      unfold v
      ring

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.planar_eigenmode
