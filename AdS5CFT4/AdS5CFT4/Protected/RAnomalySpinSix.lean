import AdS5CFT4.Protected.CartanAnomalyWeights
/-! # The actual SO(6) infinitesimal rotation induced by every Hermitian traceless SU(4) source
The coordinate orientation is (Re Z₁,Im Z₁,Re Z₂,Im Z₂,Re Z₃,Im Z₃).
We use the antisymmetric two-form A=−(infinitesimal rotation matrix);
on a positive SO(2) rotation A_{12}=q. No simultaneous diagonalization
of three sources will be required for the anomaly tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.RAnomaly
open Matrix BigOperators AdS5CFT4.SUSY.Scalar
structure Param where
  diagR:Fin 3→ℝ
  off:Fin 6→ℂ
abbrev R6:=Matrix (Fin 6) (Fin 6) ℝ
def four (p:Param):FourByFour:=
  !![(p.diagR 0:ℂ),p.off 0,p.off 1,p.off 2;
    star (p.off 0),(p.diagR 1:ℂ),p.off 3,p.off 4;
    star (p.off 1),star (p.off 3),(p.diagR 2:ℂ),p.off 5;
    star (p.off 2),star (p.off 4),star (p.off 5),(-(p.diagR 0+p.diagR 1+p.diagR 2:ℝ):ℂ)]
def coordinates (A:FourByFour):Param:=
  ⟨![(A 0 0).re,(A 1 1).re,(A 2 2).re],![A 0 1,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3]⟩
theorem physical (p:Param):(four p).IsHermitian ∧ (four p).trace=0:=by
  constructor
  · ext i j;fin_cases i <;> fin_cases j <;> simp [four,conjTranspose_apply]
  · simp [four,trace,Fin.sum_univ_four]
theorem covers {A:FourByFour} (ha:A.IsHermitian) (tr:A.trace=0):four (coordinates A)=A:=by
  have d (i:Fin 4):((A i i).re:ℂ)=A i i:=by
    apply Complex.ext
    · rfl
    · have e:=congrArg Complex.im (ha.apply i i)
      simp only [Complex.star_def,Complex.conj_im] at e;change 0=(A i i).im;linarith
  have last:-(A 0 0+A 1 1+A 2 2)=A 3 3:=by
    simp only [trace,diag_apply,Fin.sum_univ_four] at tr;linear_combination -tr
  ext i j;fin_cases i <;> fin_cases j <;> first | rfl | exact d _ | exact ha.apply _ _ | skip
  change ((-((A 0 0).re+(A 1 1).re+(A 2 2).re):ℝ):ℂ)=A 3 3
  push_cast;rw [d,d,d,last]
def vector (A:FourByFour) (z:Three):Three:=fun i=>
  Complex.I*(A*pack z+pack z*A.transpose) 0 i.succ
def complexify (x:Fin 6→ℝ):Three:=![⟨x 0,x 1⟩,⟨x 2,x 3⟩,⟨x 4,x 5⟩]
def realify (z:Three):Fin 6→ℝ:=![(z 0).re,(z 0).im,(z 1).re,(z 1).im,(z 2).re,(z 2).im]
def six (p:Param):R6:=
  let u:=fun i=>(p.off i).re
  let v:=fun i=>(p.off i).im
  let d:=p.diagR
  !![0,d 0+d 1,v 2+v 3,-u 2+u 3,-v 1+v 4,u 1+u 4;
    -(d 0+d 1),0,-u 2-u 3,-v 2+v 3,u 1-u 4,v 1+v 4;
    -(v 2+v 3),-(-u 2-u 3),0,d 0+d 2,v 0+v 5,-u 0+u 5;
    -(-u 2+u 3),-(-v 2+v 3),-(d 0+d 2),0,-u 0-u 5,-v 0+v 5;
    -(-v 1+v 4),-(u 1-u 4),-(v 0+v 5),-(-u 0-u 5),0,-d 1-d 2;
    -(u 1+u 4),-(v 1+v 4),-(-u 0+u 5),-(-v 0+v 5),-(-d 1-d 2),0]
theorem actual_six_action (p:Param) (x:Fin 6→ℝ): -(six p*ᵥx)=realify (vector (four p) (complexify x)):=by
  ext i;fin_cases i <;>
    simp only [realify,vector,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply] <;>
    simp [six,realify,vector,complexify,four,pack,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,Fin.sum_univ_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.star_def] <;> ring
theorem antisymmetric (p:Param):(six p).transpose= -six p:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [six] <;> ring
end AdS5CFT4.Protected.RAnomaly
#print axioms AdS5CFT4.Protected.RAnomaly.covers
#print axioms AdS5CFT4.Protected.RAnomaly.actual_six_action
