import AdS5CFT4.SUSY.SchurIIBMajoranaJets
/-! Straight Poincare F1 at fixed sphere point with sheet coordinates
(t,z). The classical physical κ input is the normalized oriented
two-gamma pullback composed with Majorana conjugation (Drukker–
Kawamoto, hep-th/0604124 §4.2, Eq. 4.17 in a real gamma basis).
Here our matrices are not all real, so it is the already proved actual
C, not plain componentwise K. Scope: local tangent projection only,
no full F1 KSE seed evolution or Wilson line quantum theory. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin

def f1metric(L z:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 diagonal (fun i=>if i=0 then -(L/z)^2 else (L/z)^2)
def f1gamma(L z:ℝ)(i:Fin 2):M32:=
 ((L/z:ℝ):ℂ) • GALower (if i=0 then 0 else rid)
def f1volume(L z:ℝ):M32:=f1gamma L z 0*f1gamma L z 1
def f1normalized(L z:ℝ):M32:=
 ((1/√(-Matrix.det (f1metric L z)):ℝ):ℂ) • f1volume L z
def f1J:M16:=aK (gLower 0*rGamma)
def f1κ(L z:ℝ)(v:V32):V32:=f1normalized L z *ᵥ majoranaC v
def f1Q(v:V16):V16:=f1J *ᵥ majorana16 v

theorem f1_det(L z:ℝ):Matrix.det (f1metric L z)= -(L/z)^4:=by
 rw [f1metric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 ring
theorem f1_sqrt{L z:ℝ}(hL:0<L)(hz:0<z):
 √(-Matrix.det (f1metric L z))=(L/z)^2:=by
 rw [f1_det,neg_neg,show (L/z)^4=((L/z)^2)^2 by ring,Real.sqrt_sq (by positivity)]
theorem f1_normalized{L z:ℝ}(hL:0<L)(hz:0<z):
 f1normalized L z=evenA (gLower 0*rGamma):=by
 rw [f1normalized,f1_sqrt hL hz]
 simp only [f1volume,f1gamma,if_pos,show (1:Fin 2)≠0 by decide,if_false,
   smul_mul_assoc,mul_smul_comm,smul_smul,GALower_odd,aa,lower_radial]
 have E:((L/z:ℝ):ℂ)≠0:=by exact_mod_cast div_ne_zero hL.ne' hz.ne'
 have F:(((1/(L/z)^2:ℝ):ℂ)*((L/z:ℝ):ℂ))*((L/z:ℝ):ℂ)=1:=by
  push_cast
  field_simp [E]
 rw [←mul_assoc,F,one_smul]

lemma f1J_square:f1J*f1J=1:=by
 unfold f1J
 rw [aK_mul,show (gLower 0*rGamma)*(gLower 0*rGamma)=gLower 0*(rGamma*gLower 0)*rGamma by noncomm_ring]
 rw [show rGamma*gLower 0= -(gLower 0*rGamma) by rw [lower_anticomm 0 (by decide),neg_neg],
     mul_neg,neg_mul,show gLower 0*(gLower 0*rGamma)*rGamma=(gLower 0*gLower 0)*(rGamma*rGamma) by noncomm_ring,
     lower_diag,r_square,mul_one]
 have A:(η (0:Fin 5):ℂ) • (1:M)= -(1:M):=by norm_num [η]
 rw [A,neg_neg,aK_one]

theorem f1J_real(v:V16):majorana16 (f1J *ᵥ v)=f1J *ᵥ majorana16 v:=by
 unfold f1J
 rw [←aK_mul,←Matrix.mulVec_mulVec,majorana_chiral_lower_anti,
   ←lower_radial,majorana_chiral_lower_anti,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,aK_mul]

theorem f1_κ_positive{L z:ℝ}(hL:0<L)(hz:0<z)(v:V16):
 f1κ L z (left v)=left (f1Q v):=by
 rw [f1κ,f1_normalized hL hz,majorana_left]
 ext p;rcases p with p|p<;>
 simp [f1Q,f1J,evenA,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem f1Q_invol(v:V16):f1Q (f1Q v)=v:=by
 unfold f1Q
 rw [f1J_real,majorana16_twice,Matrix.mulVec_mulVec,f1J_square,Matrix.one_mulVec]
lemma f1Q_add(u v:V16):f1Q (u+v)=f1Q u+f1Q v:=by
 rw [f1Q,majorana16_add,Matrix.mulVec_add,f1Q,f1Q]
lemma f1Q_smul(r:ℝ)(v:V16):f1Q (r • v)=r • f1Q v:=by
 rw [f1Q,majorana16_real_smul,Matrix.mulVec_smul,f1Q]

def f1Fixed:Submodule ℝ V16 where
 carrier:={v|f1Q v=v}
 zero_mem':=by
  change f1J *ᵥ majorana16 (0:V16)=0
  rw [show majorana16 (0:V16)=0 from MWconj.map_zero,Matrix.mulVec_zero]
 add_mem':=by intro u v hu hv;change f1Q (u+v)=_;rw [f1Q_add,hu,hv]
 smul_mem':=by intro r v hv;change f1Q (r • v)=_;rw [f1Q_smul,hv]

theorem local_F1_condition{L z:ℝ}(hL:0<L)(hz:0<z)(v:V16):
 f1κ L z (left v)=left v ↔ v∈f1Fixed:=by
 rw [f1_κ_positive hL hz]
 change left (f1Q v)=left v ↔ f1Q v=v
 exact ⟨fun h=>left_inj_real h,fun h=>congrArg left h⟩
#print axioms f1_normalized
#print axioms f1J_real
#print axioms f1Q_invol
#print axioms local_F1_condition
end AdS5CFT4.SUSY.IIBSpin
