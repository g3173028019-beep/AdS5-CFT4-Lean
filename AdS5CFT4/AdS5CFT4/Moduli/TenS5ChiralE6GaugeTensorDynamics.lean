import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Real
section Forms
variable {F2 F3 F4:Type*} [AddCommGroup F2][Module ℝ F2][AddCommGroup F3][Module ℝ F3][AddCommGroup F4][Module ℝ F4]
def activeF(ε:ℝ)(B:F2):F2:=(sqrt 10*ε)•B
def passiveF(ε:ℝ)(B:F2):F2:=(-sqrt 10*ε)•B
def shiftedU(fu c:ℝ)(F U:F2):F2:=U+(c/fu)•F
/-- BHS arXiv1506.01385 Eq4.9 F^{aα}=√10 ε^{αβ}B_{aβ},
Eq4.10 dB=(1/√10)*_5 M_l F (component 1/(2√10) ε).
Selected active and passive tensor pair in one actual lower block.
ε squares to one, orientation may be chosen either sign. -/
theorem actual_tensor_raw_rows(D2:F2→ₗ[ℝ]F3)(Star:F2→ₗ[ℝ]F3)(ε c fu fv:ℝ)(F Bu Bv:F2)
 (hU:D2 Bu=(1/sqrt 10:ℝ)•Star (c•F+fu•activeF ε Bv))(hV:D2 Bv=(1/sqrt 10:ℝ)•Star (fv•passiveF ε Bu)):
 D2 (activeF ε Bv)=(ε*fv)•Star (passiveF ε Bu)∧D2 (passiveF ε Bu)=(-ε)•Star (c•F+fu•activeF ε Bv):=by
 have sn:Real.sqrt (10:ℝ)≠0:=(sqrt_pos.2 (by norm_num)).ne'
 constructor
 · rw [activeF,map_smul,hV,smul_smul,map_smul,smul_smul]
   have E:Real.sqrt 10*ε*(1/Real.sqrt 10)*fv=ε*fv:=by field_simp [sn] <;> ring
   rw [E]
 · rw [passiveF,map_smul,hU,smul_smul]
   have E: -Real.sqrt 10*ε*(1/Real.sqrt 10)= -ε:=by field_simp [sn] <;> ring
   rw [E]
/-- Exact differential shift, using actual Bianchi dF=0. -/
theorem actual_tensor_shift(D2:F2→ₗ[ℝ]F3)(Star:F2→ₗ[ℝ]F3)(ε c fu fv:ℝ)(F U V:F2)(fn:fu≠0)(hF:D2 F=0)(hU:D2 U=(ε*fv)•Star V)(hV:D2 V=(-ε)•Star (c•F+fu•U)):
 D2 (shiftedU fu c F U)=(ε*fv)•Star V∧D2 V=(-ε*fu)•Star (shiftedU fu c F U):=by
 constructor
 · unfold shiftedU;rw [map_add,map_smul,hF,hU,smul_zero,add_zero]
 · have E:c•F+fu•U=fu•shiftedU fu c F U:=by
     unfold shiftedU;rw [smul_add,smul_smul]
     have H:fu*(c/fu)=c:=by field_simp [fn]
     rw [H];abel
   rw [hV,E,map_smul,smul_smul]
/-- Exterior d²=0 implies the shifted tensor is co-closed, so
original Maxwell–tensor kinetic offdiagonal row decouples exactly. -/
theorem actual_tensor_coclosed(D2:F2→ₗ[ℝ]F3)(D3:F3→ₗ[ℝ]F4)(Star:F2→ₗ[ℝ]F3)(ε fu:ℝ)(U V:F2)(en:ε≠0)(fn:fu≠0)(dd:∀z,D3 (D2 z)=0)(hV:D2 V=(-ε*fu)•Star U):D3 (Star U)=0:=by
 have H:=congrArg D3 hV;rw [dd,map_smul] at H
 exact (smul_eq_zero.mp H.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr en) fn)
theorem actual_Maxwell_shift(D3:F3→ₗ[ℝ]F4)(Star:F2→ₗ[ℝ]F3)(fg fu c:ℝ)(F U:F2)(fn:fu≠0)(co:D3 (Star (shiftedU fu c F U))=0):D3 (Star (fg•F+c•U))=(fg-c^2/fu)•D3 (Star F):=by
 have E:fg•F+c•U=(fg-c^2/fu)•F+c•shiftedU fu c F U:=by
   unfold shiftedU;rw [smul_add,smul_smul,sub_smul]
   have H:c*(c/fu)=c^2/fu:=by ring
   rw [H];abel
 rw [E];simp only [map_add,map_smul,co,smul_zero,add_zero]
/-- Standard 5d Lorentz Hodge identity *₃*₂=−1, stated precisely
as geometric input. Original first-order pair gives real mass²=fu fv. -/
theorem actual_tensor_squared(D2:F2→ₗ[ℝ]F3)(Star:F2→ₗ[ℝ]F3)(Back:F3→ₗ[ℝ]F2)(ε fu fv:ℝ)(U V:F2)(es:ε^2=1)(ss:∀z,Back (Star z)= -z)(hU:D2 U=(ε*fv)•Star V)(hV:D2 V=(-ε*fu)•Star U):
 Back (D2 (Back (D2 U)))= -(fu*fv)•U∧Back (D2 (Back (D2 V)))= -(fu*fv)•V:=by
 have A:Back (D2 U)= -(ε*fv)•V:=by rw [hU,map_smul,ss,smul_neg,neg_smul]
 have B:Back (D2 V)=(ε*fu)•U:=by rw [hV,map_smul,ss,smul_neg,←neg_smul,neg_mul,neg_neg]
 constructor
 · rw [A,map_smul,map_smul,B,smul_smul]
   have E: -(ε*fv)*(ε*fu)= -(fu*fv):=by linear_combination (-(fu*fv))*(es)
   rw [E]
 · rw [B,map_smul,map_smul,A,smul_smul]
   have E:(ε*fu)*(-(ε*fv))= -(fu*fv):=by linear_combination (-(fu*fv))*(es)
   rw [E]
end Forms
#print axioms actual_tensor_raw_rows
#print axioms actual_tensor_shift
#print axioms actual_tensor_coclosed
#print axioms actual_Maxwell_shift
#print axioms actual_tensor_squared
end AdS5CFT4.Moduli.ChiralE6
