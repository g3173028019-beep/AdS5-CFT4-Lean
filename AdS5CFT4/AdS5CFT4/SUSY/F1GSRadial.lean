import AdS5CFT4.SUSY.F1GSRealModes
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Exact zero-line-momentum radial solutions of the derived
straight-string GS Dirac operator. With standard AdS₂ spinor
quantization, the response power is Δ=3/2 and the source power
−1/2; the dictionary choice is physical input. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.F1GS

def radialWave(d:ℝ)(v:V16)(z:ℝ):V16:=(z^d:ℝ) • v
theorem wave_jet(d:ℝ)(v:V16){z:ℝ}(hz:0<z):
 HasDerivAt (radialWave d v) ((d*z^(d-1):ℝ) • v) z:=
 (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).smul_const v
lemma scaled_jet(d:ℝ)(v:V16){z:ℝ}(hz:0<z):
 (z:ℂ) • deriv (radialWave d v) z=(d:ℂ) • radialWave d v z:=by
 rw [(wave_jet d v hz).deriv,radialWave]
 have E:z*(d*z^(d-1))=d*z^d:=by
  have H:z^(d-1)*z=z^d:=by rw [←Real.rpow_add_one hz.ne',sub_add_cancel]
  calc
   _=d*(z^(d-1)*z):=by ring
   _=_:=by rw [H]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
 change ((z:ℂ)*((d*z^(d-1):ℝ):ℂ)) • v=((d:ℂ)*((z^d:ℝ):ℂ)) • v
 rw [←Complex.ofReal_mul,←Complex.ofReal_mul,E]

theorem radial_mode_iff{L z:ℝ}(hL:0<L)(hz:0<z)(d s:ℝ)(v:V16)(hv:v≠0)
 (eig:P *ᵥ v=(s:ℂ) • v):
 gsOp L z (radialWave d v z) 0 (deriv (radialWave d v) z)=0↔d=1/2+s:=by
 rw [gs_radial_equation hL hz,scaled_jet d v hz]
 unfold radialWave
 have E:(1/2:ℂ) • ((z^d:ℝ) • v)+P *ᵥ ((z^d:ℝ) • v)=
   (z^d:ℝ) • ((1/2:ℂ) • v+(s:ℂ) • v):=by
  rw [Matrix.mulVec_smul,eig,smul_add,smul_comm (1/2:ℂ)]
 rw [E,smul_comm (d:ℂ), (smul_right_injective V16 (Real.rpow_pos_of_pos hz _).ne').eq_iff,
  ←add_smul,(smul_left_injective ℂ hv).eq_iff]
 have F:((1/2:ℝ):ℂ)=1/2:=by norm_num
 rw [←F,←Complex.ofReal_add,Complex.ofReal_inj]

theorem source_radial{L z:ℝ}(hL:0<L)(hz:0<z)(v:SourceMode):
 gsOp L z (radialWave (-1/2) v.val.val z) 0 (deriv (radialWave (-1/2) v.val.val) z)=0:=by
 by_cases H:v.val.val=0
 · rw [H,radialWave,smul_zero]
   have E:radialWave (-1/2) (0:V16)=fun _=>0:=by funext x;simp [radialWave]
   rw [E,deriv_const]
   simp [gsOp]
 · apply (radial_mode_iff hL hz (-1/2) (-1) v.val.val H (by simpa using source_eigen v)).mpr
   norm_num
theorem response_radial{L z:ℝ}(hL:0<L)(hz:0<z)(v:ResponseMode):
 gsOp L z (radialWave (3/2) v.val.val z) 0 (deriv (radialWave (3/2) v.val.val) z)=0:=by
 by_cases H:v.val.val=0
 · rw [H,radialWave,smul_zero]
   have E:radialWave (3/2) (0:V16)=fun _=>0:=by funext x;simp [radialWave]
   rw [E,deriv_const]
   simp [gsOp]
 · apply (radial_mode_iff hL hz (3/2) 1 v.val.val H (by simpa using response_eigen v)).mpr
   norm_num

/-- The independent larger radial power of this selected defect
worldsheet fermion equals the displacement multiplet fermion
dimension in standard quantization. -/
def standardDim:ℝ:=max (-1/2) (3/2)
theorem standard_dim:standardDim=3/2:=by unfold standardDim;exact max_eq_right (by norm_num)
theorem physical_mass_radius{L:ℝ}(hL:0<L): (1/L)*L=1:=one_div_mul_cancel hL.ne'

#print axioms radial_mode_iff
#print axioms source_radial
#print axioms response_radial
#print axioms standard_dim
end AdS5CFT4.SUSY.IIBSpin.F1GS
