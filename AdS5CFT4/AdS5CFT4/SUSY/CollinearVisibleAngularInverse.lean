import AdS5CFT4.SUSY.CollinearVisibleShellSummable
/-! Exact physical angular spin reconstruction at each shifted radial
energy: the normalized Gegenbauer U_j has Fourier words j,j−2,…,−j,
all equal weight 1/(j+1). The difference of neighboring nonnegative
Fourier weights t and t+2 isolates spin t, including all descendants.
The underlying positive fiber sums are genuinely summable. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone
open scoped Topology Classical

def shellRow{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t k:ℕ):ℝ:=∑'p:AngularCell ι,shellCell d E t (k,p)

def angularShellMass{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ):ℝ:=
  ∑'p:AngularCell ι,if (d p.1).dim+(p.2.1:ℝ)=E ∧ p.2.2=t then
    (d p.1).amplitude*(d p.1).B p.2.1 t/(t+1:ℝ) else 0

lemma actual_shellRow_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    Summable (shellRow d E t):=
  ((summable_prod_of_nonneg (actual_shellCell_nonneg d E t)).mp (actual_shellCell_summable d S E t)).2

lemma actual_shellTotal_rows{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    shellTotal d E t=∑'k,shellRow d E t k:=by
  unfold shellTotal shellRow
  exact (actual_shellCell_summable d S E t).tsum_prod' ((summable_prod_of_nonneg (actual_shellCell_nonneg d E t)).mp
    (actual_shellCell_summable d S E t)).1

lemma actual_shell_tail_cell{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t k:ℕ)(p:AngularCell ι):
    shellCell d E t (k+1,p)=shellCell d E (t+2) (k,p):=by
  unfold shellCell
  dsimp only
  have C:((d p.1).dim+(p.2.1:ℝ)=E ∧ (p.2.2:ℝ)-2*((k+1:ℕ):ℝ)=t)↔
    ((d p.1).dim+(p.2.1:ℝ)=E ∧ (p.2.2:ℝ)-2*(k:ℝ)=((t+2:ℕ):ℝ)):=by
    push_cast
    constructor <;> rintro ⟨A,B⟩ <;> exact ⟨A,by linarith⟩
  simp only [C]
  split_ifs with J
  · have Z:(k+1:ℕ)≤p.2.2:=by
      have L:((k+1:ℕ):ℝ)≤(p.2.2:ℝ):=by push_cast;push_cast at J;linarith [J.2,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) t]
      exact_mod_cast L
    have Y:k≤p.2.2:=by omega
    simp [primaryMode,Z,Y]
  · rfl

lemma actual_shell_head{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ):
    shellRow d E t 0=angularShellMass d E t:=by
  unfold shellRow angularShellMass
  apply tsum_congr
  intro p
  unfold shellCell
  dsimp only
  have C:((d p.1).dim+(p.2.1:ℝ)=E ∧ (p.2.2:ℝ)-2*((0:ℕ):ℝ)=t)↔
    ((d p.1).dim+(p.2.1:ℝ)=E ∧ p.2.2=t):=by simp
  simp only [C]
  split_ifs with J
  · simp [primaryMode,J.2]
  · rfl

theorem actual_fourier_shell_difference{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    shellTotal d E t=angularShellMass d E t+shellTotal d E (t+2):=by
  rw [actual_shellTotal_rows d S E t,(actual_shellRow_summable d S E t).tsum_eq_zero_add,
    actual_shell_head,actual_shellTotal_rows d S E (t+2)]
  congr 1
  apply tsum_congr
  intro k
  unfold shellRow
  exact tsum_congr (actual_shell_tail_cell d E t k)

theorem actual_visible_angular_shell_inverse{ι κ:Type*}(d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (H:∀l r,rawModeGroup (allModes d) l r=rawModeGroup (allModes e) l r):
    ∀E:ℝ,∀t:ℕ,angularShellMass d E t=angularShellMass e E t:=by
  have J(E:ℝ)(t:ℕ):shellTotal d E t=shellTotal e E t:=by
    rw [actual_shellTotal_read,actual_shellTotal_read,H]
  intro E t
  have F:=J E t
  rw [actual_fourier_shell_difference d S E t,actual_fourier_shell_difference e U E t,J E (t+2)] at F
  exact add_right_cancel F

#print axioms actual_fourier_shell_difference
#print axioms actual_visible_angular_shell_inverse
end AdS5CFT4.SUSY.CollinearVisible
