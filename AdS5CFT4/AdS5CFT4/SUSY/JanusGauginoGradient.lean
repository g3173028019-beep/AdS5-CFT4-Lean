import AdS5CFT4.SUSY.JanusProjector
/-! Selected original Janus corrected gaugino gradient,
GW 0804.2907 (2.15),(2.79),(2.80),(2.87). The source
coefficients are input; the actual Clifford reduction under
the measured half-projector is proved. Linear colour components
are arbitrary, no commuting-matrix hypothesis is needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix BigOperators Real Finset
def xg:Fin 3→M32:=![g 1,g 2,g 3]
def yg:Fin 3→M32:=![g 4,g 5,g 6]
def xslash(x:Fin 3→ℝ):M32:=∑i,(x i:ℂ) • xg i
def yslash(x:Fin 3→ℝ):M32:=∑i,(x i:ℂ) • yg i
lemma xg_anti(i:Fin 3):xg i*N= -(N*xg i):=by
 fin_cases i
 · exact g_anti 1 0 (by decide)
 · exact g_anti 2 0 (by decide)
 · exact g_anti 3 0 (by decide)
lemma yg_anti(i:Fin 3):yg i*N= -(N*yg i):=by
 fin_cases i
 · exact g_anti 4 0 (by decide)
 · exact g_anti 5 0 (by decide)
 · exact g_anti 6 0 (by decide)
lemma xslash_anti(x:Fin 3→ℝ):xslash x*N= -(N*xslash x):=by
 unfold xslash
 simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,xg_anti,smul_neg,Finset.sum_neg_distrib]
lemma yslash_anti(x:Fin 3→ℝ):yslash x*N= -(N*yslash x):=by
 unfold yslash
 simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,yg_anti,smul_neg,Finset.sum_neg_distrib]
def s1(ψ p:ℝ):ℝ:=2*p*sin ψ^2/cos ψ
def s2(ψ p:ℝ):ℝ:=2*p*sin ψ
def t1(ψ p:ℝ):ℝ:= -2*p*cos ψ
def t2(ψ p:ℝ):ℝ:= -2*p*cos ψ^2/sin ψ
def slopeX(ψ p:ℝ):ℝ:=p*sin ψ/cos ψ
def slopeY(ψ p:ℝ):ℝ:=p*cos ψ/sin ψ
def tripMix(ψ:ℝ):M32:=(sin ψ:ℂ) • X+(cos ψ:ℂ) • Y
lemma normalP(ψ:ℝ):N*P (sin ψ) (cos ψ)=tripMix ψ:=by
 unfold P tripMix B1 B2
 rw [mul_add,mul_smul_comm,mul_smul_comm,←mul_assoc,←mul_assoc,g_sq,one_mul,one_mul]
lemma mix_gate(ψ:ℝ)(ε:V32)(h:P (sin ψ) (cos ψ)*ᵥ ε=ε):
 tripMix ψ*ᵥ ε=N*ᵥ ε:=by
 rw [←normalP,←Matrix.mulVec_mulVec,h]
lemma source_X(ψ p:ℝ)(h:cos ψ≠0):
 (s1 ψ p:ℂ) • X+(s2 ψ p:ℂ) • Y=(2*slopeX ψ p:ℝ) • tripMix ψ:=by
 have H:(cos ψ:ℂ)≠0:=by exact_mod_cast h
 have Hs:(s1 ψ p:ℂ)=((2*slopeX ψ p:ℝ):ℂ)*(sin ψ:ℂ):=by
  unfold s1 slopeX
  push_cast;field_simp [H] <;>ring
 have Hc:(s2 ψ p:ℂ)=((2*slopeX ψ p:ℝ):ℂ)*(cos ψ:ℂ):=by
  exact_mod_cast (show s2 ψ p=(2*slopeX ψ p)*cos ψ by
   unfold s2 slopeX;field_simp [h])
 change _=((2*slopeX ψ p:ℝ):ℂ) • tripMix ψ
 rw [tripMix,smul_add,smul_smul,smul_smul,Hs,Hc]
lemma source_Y(ψ p:ℝ)(h:sin ψ≠0):
 (t1 ψ p:ℂ) • X+(t2 ψ p:ℂ) • Y=(-2*slopeY ψ p:ℝ) • tripMix ψ:=by
 have H:(sin ψ:ℂ)≠0:=by exact_mod_cast h
 have Hs:(t1 ψ p:ℂ)=((-2*slopeY ψ p:ℝ):ℂ)*(sin ψ:ℂ):=by
  exact_mod_cast (show t1 ψ p=(-2*slopeY ψ p)*sin ψ by
   unfold t1 slopeY;field_simp [h])
 have Hc:(t2 ψ p:ℂ)=((-2*slopeY ψ p:ℝ):ℂ)*(cos ψ:ℂ):=by
  unfold t2 slopeY
  push_cast;field_simp [H] <;>ring
 change _=((-2*slopeY ψ p:ℝ):ℂ) • tripMix ψ
 rw [tripMix,smul_add,smul_smul,smul_smul,Hs,Hc]
def correction(ψ p:ℝ)(x y:Fin 3→ℝ):M32:=(1/2:ℂ) •
 (xslash x*((s1 ψ p:ℂ) • X+(s2 ψ p:ℂ) • Y)+yslash y*((t1 ψ p:ℂ) • X+(t2 ψ p:ℂ) • Y))
theorem actual_correction(ψ p:ℝ)(x y:Fin 3→ℝ)(ε:V32)(S:sin ψ≠0)(C:cos ψ≠0)
 (h:P (sin ψ) (cos ψ)*ᵥ ε=ε):
 correction ψ p x y*ᵥ ε=
 -(slopeX ψ p:ℂ) • ((N*xslash x)*ᵥ ε)+(slopeY ψ p:ℂ) • ((N*yslash y)*ᵥ ε):=by
 unfold correction
 rw [source_X ψ p C,source_Y ψ p S,Matrix.smul_mulVec,Matrix.add_mulVec,mul_smul_comm,mul_smul_comm,
  Matrix.smul_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,mix_gate ψ ε h,
  Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,xslash_anti,yslash_anti,Matrix.neg_mulVec,Matrix.neg_mulVec]
 push_cast
 module
def correctedGradient(ψ p:ℝ)(x y dx dy:Fin 3→ℝ):M32:=
 N*xslash dx+N*yslash dy+correction ψ p x y
theorem actual_gradient(ψ p:ℝ)(x y dx dy:Fin 3→ℝ)(ε:V32)(S:sin ψ≠0)(C:cos ψ≠0)
 (h:P (sin ψ) (cos ψ)*ᵥ ε=ε):
 correctedGradient ψ p x y dx dy*ᵥ ε=
 ((N*xslash dx)*ᵥ ε-(slopeX ψ p:ℂ) • ((N*xslash x)*ᵥ ε))+
 ((N*yslash dy)*ᵥ ε+(slopeY ψ p:ℂ) • ((N*yslash y)*ᵥ ε)):=by
 rw [correctedGradient,Matrix.add_mulVec,Matrix.add_mulVec,actual_correction ψ p x y ε S C h]
 rw [neg_smul]
 abel
#print axioms actual_correction
#print axioms actual_gradient
end AdS5CFT4.SUSY.IIBSpin.Janus
