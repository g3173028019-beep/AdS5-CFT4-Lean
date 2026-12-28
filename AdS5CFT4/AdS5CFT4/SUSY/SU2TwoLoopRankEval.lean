import AdS5CFT4.SUSY.SU2TwoLoopDoubleSource
/-! Evaluation of actual trace-free field coordinates at a
pair of literal complex matrices. This provides physically
independent finite-rank test points, rather than assigning
abstract values to trace labels. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def pairMat{N:ℕ}(X Y:Mat N ℂ)(a:Fin 2):Mat N ℂ:=if a=0 then X else Y
def evPair{N:ℕ}(X Y:Mat N ℂ):Poly 2 N→+*ℂ:=MvPolynomial.eval (fun q=>pairMat X Y q.1 q.2.1 q.2.2)
lemma evZPair{N:ℕ}(X Y:Mat N ℂ)(a:Fin 2):(SL2Finite.Z (N:=N) a).map (evPair X Y)=pairMat X Y a:=by
 apply Matrix.ext;intro i j;simp [SL2Finite.Z,evPair]
lemma evSPair{N:ℕ}(X Y:Mat N ℂ)(hx:trace X=0)(hy:trace Y=0)(a:Fin 2):
 (S (N:=N) a).map (evPair X Y)=pairMat X Y a:=by
 have E0:evPair X Y (trace (SL2Finite.Z a))=0:=by
   rw [AddMonoidHom.map_trace,evZPair,pairMat]
   split <;> assumption
 have ZR(i j:Fin N):evPair X Y (SL2Finite.Z a i j)=pairMat X Y a i j:=by simp [SL2Finite.Z,evPair]
 apply Matrix.ext;intro i j
 change evPair X Y (S a i j)=pairMat X Y a i j
 simp only [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,ZR,E0,mul_zero,zero_mul,sub_zero]
lemma ev4Pair{N:ℕ}(X Y:Mat N ℂ)(hx:trace X=0)(hy:trace Y=0)(a b c d:Fin 2):
 evPair X Y (T4 N a b c d)=trace (pairMat X Y a*pairMat X Y b*pairMat X Y c*pairMat X Y d):=by
 unfold T4
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    evSPair X Y hx hy,evSPair X Y hx hy,evSPair X Y hx hy,evSPair X Y hx hy]
 all_goals first | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
lemma ev22Pair{N:ℕ}(X Y:Mat N ℂ)(hx:trace X=0)(hy:trace Y=0)(a b c d:Fin 2):
 evPair X Y (T22 N a b c d)=trace (pairMat X Y a*pairMat X Y b)*trace (pairMat X Y c*pairMat X Y d):=by
 unfold T22 T2
 rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,
   evSPair X Y hx hy,evSPair X Y hx hy,evSPair X Y hx hy,evSPair X Y hx hy]
 all_goals first | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
theorem evRead{N:ℕ}(X Y:Mat N ℂ)(hx:trace X=0)(hy:trace Y=0)(a b c e:ℂ):
 evPair X Y (a • A4 N+b • B4 N+c • C4 N+e • E4 N)=
 a*trace (X*Y*X*Y)+b*trace (X*X*Y*Y)+c*(trace (X*X)*trace (Y*Y))+e*trace (X*Y)^2:=by
 have H(r:ℂ)(F:Poly 2 N):evPair X Y (r • F)=r*evPair X Y F:=by exact MvPolynomial.smul_eval _ _ _
 simp only [map_add,H]
 rw [A4,B4,C4,E4,ev4Pair X Y hx hy,ev4Pair X Y hx hy,ev22Pair X Y hx hy,ev22Pair X Y hx hy]
 simp [pairMat,pow_two]
#print axioms evRead
end AdS5CFT4.SUSY.SU2TwoLoop
