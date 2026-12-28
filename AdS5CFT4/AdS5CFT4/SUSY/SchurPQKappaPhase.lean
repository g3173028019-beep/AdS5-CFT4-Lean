import AdS5CFT4.SUSY.SchurF1KappaSheet
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! The genuine classical charged-string projection takes the
normalized two-gamma volume times the phase of the complex
worldsheet tension and the physical Majorana conjugation.
External classical input: Cederwall–Townsend hep-th/9709002v3,
Eqs. (2.11), (3.12), (4.1)–(4.2).
The constant U(1) frame is calibrated to the already used F1
orientation. No quantum existence of arbitrary (p,q) strings. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

lemma Q_complex_smul(c:ℂ)(v:V16):f1Q (c • v)=star c • f1Q v:=by
 rw [f1Q,majorana16_smul,Matrix.mulVec_smul,f1Q]
def phaseQ(c:ℂ)(v:V16):V16:=c • f1Q v
lemma phaseQ_add(c:ℂ)(u v:V16):phaseQ c (u+v)=phaseQ c u+phaseQ c v:=by
 rw [phaseQ,f1Q_add,smul_add,phaseQ,phaseQ]
lemma phaseQ_real_smul(c:ℂ)(r:ℝ)(v:V16):phaseQ c (r • v)=r • phaseQ c v:=by
 rw [phaseQ,f1Q_smul,smul_comm,phaseQ]
lemma phaseQ_complex_smul(c a:ℂ)(v:V16):phaseQ c (a • v)=star a • phaseQ c v:=by
 rw [phaseQ,Q_complex_smul,smul_comm,phaseQ]
lemma phase_unit(c:ℂ)(h:‖c‖=1):c*star c=1:=by
 change c*(starRingEnd ℂ) c=1
 rw [Complex.mul_conj',h]
 norm_num
theorem phaseQ_square{c:ℂ}(h:‖c‖=1)(v:V16):phaseQ c (phaseQ c v)=v:=by
 rw [phaseQ,phaseQ,Q_complex_smul,f1Q_invol,smul_smul,phase_unit c h,one_smul]

def phaseκ(c:ℂ)(L z:ℝ)(v:V32):V32:=c • f1κ L z v
theorem phaseκ_positive{L z:ℝ}(hL:0<L)(hz:0<z)(c:ℂ)(v:V16):
 phaseκ c L z (left v)=left (phaseQ c v):=by
 rw [phaseκ,f1_κ_positive hL hz,phaseQ,left_smul]
def phaseFixed(c:ℂ):Submodule ℝ V16 where
 carrier:={v|phaseQ c v=v}
 zero_mem':=by
  change c • f1Q (0:V16)=0
  rw [show f1Q (0:V16)=0 from Qlinear.map_zero,smul_zero]
 add_mem':=by intro u v hu hv;change phaseQ c (u+v)=_;rw [phaseQ_add,hu,hv]
 smul_mem':=by intro r v hv;change phaseQ c (r • v)=_;rw [phaseQ_real_smul,hv]

/-- A nonzero half-phase scalar always exists for a unit phase;
its sign need not be chosen continuously across a branch cut. -/
lemma half_phase(c:ℂ)(hc:‖c‖=1):∃u:ℂ,u≠0 ∧ c*star u=u:=by
 obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq c (n:=2) (by decide)
 have hn:‖u‖^2=1:=by rw [←norm_pow,hu,hc]
 have h1:‖u‖=1:=by nlinarith [norm_nonneg u]
 have h0:u≠0:=by
  intro h;rw [h,norm_zero] at h1;norm_num at h1
 refine ⟨u,h0,?_⟩
 rw [←hu,pow_two,mul_assoc,phase_unit u h1,mul_one]
lemma phase_intertwine(c u:ℂ)(h:c*star u=u)(v:V16):
 phaseQ c (u • v)=u • f1Q v:=by
 rw [phaseQ,Q_complex_smul,smul_smul,h]

def phaseFixedEquiv(c u:ℂ)(hu:u≠0)(h:c*star u=u):f1Fixed≃ₗ[ℝ]phaseFixed c where
 toFun v:=⟨u • v.val,by
  change phaseQ c (u • v.val)=_
  rw [phase_intertwine c u h,show f1Q v.val=v.val from v.property]⟩
 invFun v:=⟨u⁻¹ • v.val,by
  change f1Q (u⁻¹ • v.val)=u⁻¹ • v.val
  have E:=phase_intertwine c u h (u⁻¹ • v.val)
  rw [smul_smul,mul_inv_cancel₀ hu,one_smul,show phaseQ c v.val=v.val from v.property] at E
  have F:=congrArg (fun x:V16=>u⁻¹ • x) E
  rw [smul_smul,inv_mul_cancel₀ hu,one_smul] at F
  exact F.symm⟩
 left_inv:=by intro v;apply Subtype.ext;change u⁻¹ • (u • v.val)=v.val
              rw [smul_smul,inv_mul_cancel₀ hu,one_smul]
 right_inv:=by intro v;apply Subtype.ext;change u • (u⁻¹ • v.val)=v.val
               rw [smul_smul,mul_inv_cancel₀ hu,one_smul]
 map_add':=by intro v w;apply Subtype.ext;exact smul_add u v.val w.val
 map_smul':=by intro r v;apply Subtype.ext;exact smul_comm u r v.val

theorem phaseFixed_dim{c:ℂ}(h:‖c‖=1):Module.finrank ℝ (phaseFixed c)=16:=by
 obtain ⟨u,hu,H⟩:=half_phase c h
 rw [←LinearEquiv.finrank_eq (phaseFixedEquiv c u hu H),F1_fixed_dim]

lemma f1Wave_complex_smul(c:ℂ)(f:V16)(t z:ℝ):
 f1Wave (c • f) t z=c • f1Wave f t z:=by
 unfold f1Wave f1Rplus f1Rminus
 simp only [Matrix.mulVec_smul,←smul_add,←smul_sub]
 simp only [smul_comm (1/2:ℝ) c,smul_comm t c,smul_comm (z^(1/2:ℝ):ℝ) c,
   smul_comm (z^(-1/2:ℝ):ℝ) c,←smul_add]
theorem phaseQ_sheet(c:ℂ)(f:V16)(t z:ℝ):
 phaseQ c (f1Wave f t z)=f1Wave (phaseQ c f) t z:=by
 rw [phaseQ,Q_sheet_wave,phaseQ,f1Wave_complex_smul]
theorem phase_actual_projection_iff{L:ℝ}(hL:0<L)(c:ℂ)(f:V16):
 (∀t z:ℝ,0<z→phaseκ c L z (packed f (f1x t) z)=packed f (f1x t) z)
 ↔ f∈phaseFixed c:=by
 constructor
 · intro h
   have E:=h 0 1 (by norm_num)
   rw [actual_f1_wave,f1Wave_initial,phaseκ_positive hL (by norm_num)] at E
   exact left_inj_real E
 · intro h t z hz
   have H:phaseQ c f=f:=h
   rw [actual_f1_wave,phaseκ_positive hL hz,phaseQ_sheet,H,]
#print axioms phaseQ_square
#print axioms phaseFixed_dim
#print axioms phase_actual_projection_iff
end AdS5CFT4.SUSY.IIBSpin
