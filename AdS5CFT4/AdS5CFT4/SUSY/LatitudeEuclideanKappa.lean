import AdS5CFT4.SUSY.LatitudeCount
/-! Correct Euclidean F1 probe: positive-chirality IIB spinors
are complexified into an independent doublet. Import the precise
classical continuation from Faraggi–Moreno arXiv:2405.20391
App.A (A.1–A.3) and App.B (B.3–B.4). The physical pullback has
two spacelike directions, so J²=−1 and the Euclidean projector
is i J σ₃. Merely using the Lorentzian Majorana antilinear
operation C on this Euclidean volume gives square −1; that
operation cannot be carried over without continuation. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def eRad(d:ℝ):M32:=P+(d:ℂ) • A
def eAng(r s:ℝ):M32:=(r:ℂ) • Q+(s:ℂ) • B
def eGram(r s d:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 diagonal (fun i=>if i=0 then 1+d^2 else r^2+s^2)
def eNorm(r s d:ℝ):ℝ:=√(Matrix.det (eGram r s d))
def eVol(r s d:ℝ):M32:=((eNorm r s d:ℂ)⁻¹) • (eRad d*eAng r s)
theorem eDet(r s d:ℝ):Matrix.det (eGram r s d)=(1+d^2)*(r^2+s^2):=by
 rw [eGram,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
lemma eNorm_pos{r s d:ℝ}(hr:0<r):0<eNorm r s d:=by
 rw [eNorm,eDet]
 apply Real.sqrt_pos.2
 positivity
lemma eRad_slash(d:ℝ):eRad d=slash (![1,0,(d:ℂ),0,0]:Fin 5→ℂ):=by
 simp [eRad,slash,Fin.sum_univ_succ]
lemma eAng_slash(r s:ℝ):eAng r s=slash (![0,(r:ℂ),0,(s:ℂ),0]:Fin 5→ℂ):=by
 simp [eAng,slash,Fin.sum_univ_succ]
lemma eRad_sq(d:ℝ):eRad d*eRad d=((1+d^2:ℝ):ℂ) • (1:M32):=by
 rw [eRad_slash,slash_square]
 simp [Fin.sum_univ_succ,pow_two]
lemma eAng_sq(r s:ℝ):eAng r s*eAng r s=((r^2+s^2:ℝ):ℂ) • (1:M32):=by
 rw [eAng_slash,slash_square]
 simp [Fin.sum_univ_succ,pow_two]
lemma eAnti(r s d:ℝ):eRad d*eAng r s= -(eAng r s*eRad d):=by
 have E:=slash_cliff (![1,0,(d:ℂ),0,0]:Fin 5→ℂ) (![0,(r:ℂ),0,(s:ℂ),0]:Fin 5→ℂ)
 rw [←eRad_slash,←eAng_slash] at E
 simp [Fin.sum_univ_succ] at E
 exact eq_neg_of_add_eq_zero_left E

theorem eVol_sq{r s d:ℝ}(hr:0<r):eVol r s d*eVol r s d= -(1:M32):=by
 unfold eVol
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,
  show (eRad d*eAng r s)*(eRad d*eAng r s)=eRad d*(eAng r s*eRad d)*eAng r s by noncomm_ring,
  show eAng r s*eRad d= -(eRad d*eAng r s) by rw [eAnti,neg_neg],
  mul_neg,neg_mul,show eRad d*(eRad d*eAng r s)*eAng r s=(eRad d*eRad d)*(eAng r s*eAng r s) by noncomm_ring,
  eRad_sq,eAng_sq,smul_mul_assoc,mul_smul_comm,smul_smul,mul_one,smul_neg,smul_smul]
 have h0:(eNorm r s d:ℂ)≠0:=by exact_mod_cast (eNorm_pos (s:=s) (d:=d) hr).ne'
 have E:(eNorm r s d:ℂ)^2=((1+d^2:ℝ):ℂ)*((r^2+s^2:ℝ):ℂ):=by
  exact_mod_cast (show eNorm r s d^2=(1+d^2)*(r^2+s^2) by rw [eNorm,eDet,Real.sq_sqrt (by positivity)])
 rw [←E,pow_two]
 have F:(eNorm r s d:ℂ)⁻¹*(eNorm r s d:ℂ)⁻¹*(eNorm r s d*(eNorm r s d:ℂ))=1:=by
  field_simp [h0]
 rw [F,one_smul]

lemma lg_real(i:Fin 5):realOperator (lg i):=by
 fin_cases i <;>simp only [lg]
 · exact Majorana_Clifford (Sum.inl 1)
 · exact Majorana_Clifford (Sum.inl 2)
 · exact Majorana_Clifford (Sum.inr 0)
 · exact Majorana_Clifford (Sum.inr 1)
 · exact Majorana_Clifford (Sum.inr 2)
lemma eRad_real(d:ℝ):realOperator (eRad d):=
 realOp_add (lg_real 0) (realOp_real_smul d A (lg_real 2))
lemma eAng_real(r s:ℝ):realOperator (eAng r s):=
 realOp_add (realOp_real_smul r Q (lg_real 1)) (realOp_real_smul s B (lg_real 3))
lemma eVol_real(r s d:ℝ):realOperator (eVol r s d):=by
 rw [eVol,←Complex.ofReal_inv]
 exact realOp_real_smul _ _ (realOp_mul (eRad_real d) (eAng_real r s))
def badLorentzQ(r s d:ℝ)(v:V32):V32:=eVol r s d *ᵥ majoranaC v
theorem badLorentz_square{r s d:ℝ}(hr:0<r)(v:V32):
 badLorentzQ r s d (badLorentzQ r s d v)= -v:=by
 unfold badLorentzQ
 rw [eVol_real r s d,majoranaC_twice,Matrix.mulVec_mulVec,eVol_sq hr,Matrix.neg_mulVec,Matrix.one_mulVec]
theorem no_naive_fixed{r s d:ℝ}(hr:0<r)(v:V32)
 (h:badLorentzQ r s d v=v):v=0:=by
 have E:=badLorentz_square (s:=s) (d:=d) hr v
 rw [h,h] at E
 have F:(2:ℂ) • v=0:=by rw [two_smul];nth_rw 2 [E];abel
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)

-- In the σ₂ eigenbasis, σ₃ exchanges the two independent
-- complex Weyl spinors. No relation by conjugation is imposed.
def eK(r s d:ℝ)(p:V32×V32):V32×V32:=
 (Complex.I • (eVol r s d *ᵥ p.2),Complex.I • (eVol r s d *ᵥ p.1))
theorem eK_square{r s d:ℝ}(hr:0<r)(p:V32×V32):eK r s d (eK r s d p)=p:=by
 apply Prod.ext <;>simp only [eK,Matrix.mulVec_smul,smul_smul,Complex.I_mul_I,neg_one_smul,Matrix.mulVec_mulVec,
  eVol_sq hr,Matrix.neg_mulVec,Matrix.one_mulVec,neg_neg]
#print axioms eVol_sq
#print axioms no_naive_fixed
#print axioms eK_square
end AdS5CFT4.SUSY.IIBSpin.Latitude
