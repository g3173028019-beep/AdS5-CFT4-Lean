import AdS5CFT4.Protected.ConformalShape
import AdS5CFT4.Protected.MellinRealTransform

/-! # The scalar no-derivative AdS₅ contact has a constant stripped Mellin amplitude
Fix the symmetric conformal-flux prefactor (x₁₃² x₂₄²)^(-Δ). In the resulting
scalar profile convention, the positive double Mellin measure is U^(s−1)
V^(t−1)dUdV; this differs by trivial shifts from other inverse conventions.
No Ward projection, supergravity-exchange normalizations, or loop effects. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory
def amplitude (d:ℝ) := π^2*Gamma (2*d-2)/(2*Gamma d^4)
def contactProfile (d U V:ℝ) := (amplitude d*Gamma (2*d))*profile d U V

theorem physical_contact {d:ℝ} (hd:1<d) {x y w v:E4} (h:separated x y w v) :
    D d x y w v=((dist x w*dist y v)^2)⁻¹^d*contactProfile d (U x y w v) (V x y w v) := by
  rw [physical_shape hd h];unfold contactProfile amplitude profile;ring

theorem constant_contact (b:Strip) :
    (∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*contactProfile b.d uv.1 uv.2 ∂pairs) =
    amplitude b.d*(Gamma b.s^2*Gamma b.t^2*Gamma b.k^2) := by
  have eq (uv:Pair): uv.1^(b.s-1)*uv.2^(b.t-1)*contactProfile b.d uv.1 uv.2 =
    (amplitude b.d*Gamma (2*b.d))*(uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.d uv.1 uv.2) := by
    unfold contactProfile;ring
  simp_rw [eq];rw [integral_const_mul]
  change (amplitude b.d*Gamma (2*b.d))*transform b=_
  rw [real_mellin];generalize eG:Gamma (2*b.d)=G
  have hg:G≠0 := eG ▸ (Gamma_pos_of_pos (show 0<2*b.d by linarith [b.hd])).ne'
  field_simp [hg]

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.physical_contact
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.constant_contact
