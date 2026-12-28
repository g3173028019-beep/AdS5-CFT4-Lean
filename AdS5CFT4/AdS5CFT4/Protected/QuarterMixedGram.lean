import AdS5CFT4.Protected.QuarterMixedPDerivative
import AdS5CFT4.Protected.TracelessDoubleQuadraticNorm
import AdS5CFT4.Protected.Mixed2244CrossedMeasure
/-! Binding to the original finite-rank measured Gram of the
protected/nonprotected states and of their common centered
quadratic Y descendant. No fitted color multiplicity. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter AdS5CFT4.Protected
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.TraceSplit (tr mat tr_two)
open scoped Classical ComplexConjugate

lemma D_rename(N:ℕ):rename (embed N) (Dpoly N)=wiredK N:=by
 have H:wiredK N=basis N 2-basis N 3:=by
    unfold wiredK wiredPacket
    norm_num [kC,Fin.sum_univ_succ,map_neg]
    ring
 rw [H,Dpoly,map_sub,←trace_is_wiring N 2,←trace_is_wiring N 3]
 rfl

lemma P_rename(N:ℕ):rename (embed N) (physicalP N)=wiredP N:=by
 simp [physicalP,wiredP,wiredPacket,map_sum,map_mul,rename_C,trace_is_wiring]

theorem actual_D_norm(N:ℕ):Gaussian.inner (Dpoly N) (Dpoly N)=3*(N:ℂ)^2*((N:ℂ)^2-1):=by
 rw [←gaussian_rename_isometry (embed N),D_rename]
 exact wired_K_norm N

theorem actual_PD_orthogonal(N:ℕ):Gaussian.inner (physicalP N) (Dpoly N)=0:=by
 rw [←gaussian_rename_isometry (embed N),P_rename,D_rename]
 exact wired_P_K_orthogonal N

def yEmbed(N:ℕ):Fin N×Fin N↪Coord (Fin N) where
 toFun e:=(true,e)
 inj':=by intro a b H;exact congrArg Prod.snd H

lemma y_trace1(N:ℕ):rename (yEmbed N) (tr N 1)=obs [true]:=by
 simp [tr,mat,obs,word,Matrix.trace,letter,map_sum,rename_X,yEmbed]
 rfl

lemma y_trace2(N:ℕ):rename (yEmbed N) (tr N 2)=obs [true,true]:=by
 rw [tr_two]
 simp [obs,word,Matrix.trace,Matrix.mul_apply,map_sum,map_mul,rename_X,letter,yEmbed]
 rfl

theorem actual_Ytwo_norm(N:ℕ)(hN:0<N):Gaussian.inner (Ytwo N) (Ytwo N)=2*((N:ℂ)^2-1):=by
 have E:rename (yEmbed N) (OneBridge.tTrace N 2)=Ytwo N:=by
   rw [OneBridge.t2 hN,map_sub,map_mul,rename_C,map_pow,y_trace1,y_trace2]
   rfl
 rw [←E,gaussian_rename_isometry (yEmbed N)]
 exact OneBridge.centered_norm2 hN

#print axioms actual_D_norm
#print axioms actual_PD_orthogonal
#print axioms actual_Ytwo_norm
end AdS5CFT4.Protected.QuarterMixed
