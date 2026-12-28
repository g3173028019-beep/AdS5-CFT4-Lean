import AdS5CFT4.SUSY.HolomorphicGiantKappa
import AdS5CFT4.SUSY.SchurGiantCenterTime

/-! Actual global-AdS center Killing spinor time transport of the
selected holomorphic giant family. Its image stays in the same
universal pure-spinor line times the lower AdS eigenspace, so the
local κ proof applies at every regular adapted patch (including
when the frame varies with time). This is not a global atlas or
the full D3 worldvolume Euler–Lagrange problem. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant

lemma selected_centerGamma(a:Fin 2→ℂ):centerGamma *ᵥ selectedSeed a=(-Complex.I) • selectedSeed a:=by
 rw [centerGamma,selectedSeed,aK_tensor,lower_eigen,tens_smul_right]
def phase(L t:ℝ):ℂ:=(cos (t/(2*L)):ℝ)-Complex.I*(sin (t/(2*L)):ℝ)
lemma center_selected(L t:ℝ)(a:Fin 2→ℂ):centerSpin L t (selectedSeed a)=phase L t • selectedSeed a:=by
 rw [centerSpin,selected_centerGamma,phase]
 ext i
 simp [Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
 ring
lemma selected_smul(c:ℂ)(a:Fin 2→ℂ):c • selectedSeed a=selectedSeed (c • a):=by
 unfold selectedSeed
 have E:lowerAdS (c • a)=c • lowerAdS a:=by ext i;rcases i with i|i<;>simp [lowerAdS]
 rw [E,tens_smul_right]
theorem time_patch(F:Adapted){L c s:ℝ}(Lp:0<L)(sp:0<s)(h:c^2+s^2=1)(t:ℝ)(a:Fin 2→ℂ):
 (κ F L c s).submatrix Sum.inl Sum.inl *ᵥ centerSpin L t (selectedSeed a)=centerSpin L t (selectedSeed a):=by
 rw [center_selected,selected_smul,selected_kappa F Lp sp h]
theorem time_inj(L t:ℝ):Function.Injective (fun a:Fin 2→ℂ=>centerSpin L t (selectedSeed a)):=by
 intro a b H
 have E:=congrArg (centerSpin L (-t)) H
 exact selected_injective (by simpa only [centerSpin_inverse] using E)
#print axioms time_patch
#print axioms time_inj
end AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
