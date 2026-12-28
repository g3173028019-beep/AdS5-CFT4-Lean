import AdS5CFT4.Protected.GiantWorldvolumeStarDet

/-! Real antisymmetric U(1) field strength in the four-dimensional
unit Lorentz frame. The actual determinant jet with arbitrary
symmetric metric first time/space mixing and arbitrary second
metric entries adds exactly the Maxwell quadratic, with no mixed
scalar/gauge cross term. This is not a Maxwell action imported by
assumption. The magnitude scale F is the dimensionless original
2πα' F_phys/L². -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Matrix

def fieldStrength(E B:Fin 3→ℝ):Fin 4→Fin 4→ℝ:=
 !![0,E 0,E 1,E 2;
  -E 0,0,B 2,-B 1;
  -E 1,-B 2,0,B 0;
  -E 2,B 1,-B 0,0]

def sq3(x:Fin 3→ℝ):ℝ:=x 0^2+x 1^2+x 2^2

def gaugeStarData(S t1 t2 s1:ℝ)(m n n' E B:Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):Fin 4→Fin 4→Data:=
 !![⟨-S,t1,t2⟩,⟨0,m 0+E 0,n 0⟩,⟨0,m 1+E 1,n 1⟩,⟨0,m 2+E 2,n 2⟩;
    ⟨0,m 0-E 0,n' 0⟩,⟨S,s1,K 0 0⟩,⟨0,B 2,K 0 1⟩,⟨0,-B 1,K 0 2⟩;
    ⟨0,m 1-E 1,n' 1⟩,⟨0,-B 2,K 1 0⟩,⟨S,s1,K 1 1⟩,⟨0,B 0,K 1 2⟩;
    ⟨0,m 2-E 2,n' 2⟩,⟨0,B 1,K 2 0⟩,⟨0,-B 0,K 2 1⟩,⟨S,s1,K 2 2⟩]

def gaugeCorrection(S:ℝ)(E B:Fin 3→ℝ):Data:=⟨0,0,S^2*(sq3 B-sq3 E)⟩

theorem field_antisym(E B:Fin 3→ℝ)(i j:Fin 4):fieldStrength E B i j= -fieldStrength E B j i:=by
 fin_cases i <;>fin_cases j <;>simp [fieldStrength]

theorem gaugeStarData_read(S t1 t2 s1:ℝ)(m n n' E B:Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):
 gaugeStarData S t1 t2 s1 m n n' E B K=fun i j=>jadd (starData S t1 t2 s1 m n n' K i j) ⟨0,fieldStrength E B i j,0⟩:=by
 funext i j;fin_cases i <;>fin_cases j <;>simp [gaugeStarData,starData,jadd,fieldStrength,sub_eq_add_neg]

theorem actual_gauge_det(S t1 t2 s1:ℝ)(m n n' E B:Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):
 jneg (det4Data (gaugeStarData S t1 t2 s1 m n n' E B K))=
 jadd (negativeStarDet S t1 t2 s1 m K) (gaugeCorrection S E B):=by
 unfold det4Data minorData det3Data gaugeStarData negativeStarDet gaugeCorrection sq3 jthree jmul jadd jsub jneg
 simp only [minor_succAbove_read]
 norm_num [Fin.succ,Fin.castSucc,Matrix.of_apply,jmul,jadd,jsub,jneg] <;>congr 1 <;>ring_nf <;>simp

#print axioms actual_gauge_det
#print axioms gaugeStarData_read
end AdS5CFT4.Protected.GiantFluct
