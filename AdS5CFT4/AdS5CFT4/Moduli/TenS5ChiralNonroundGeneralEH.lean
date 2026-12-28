import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralMetricRead
import AdS5CFT4.Moduli.TenS5ScalarKineticEinstein
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralEH
open Matrix Finset ScalarKineticEinstein
open ChiralNonroundGeneralMetric (M5)
open scoped BigOperators Matrix
def ehK(l:M5):ℝ:= -(l*l).trace/4-l.trace^2/12
lemma actual_slice_norm(c:ℝ)(l:M5):
 (sliceB (4*c) l*sliceB (4*c) l).trace=4*c^2+(l*l).trace/4:=by
 simp [sliceB,Matrix.fromBlocks_multiply,Matrix.trace_fromBlocks,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] <;>ring
abbrev Slice:=Matrix (Fin 4⊕Fin 5) (Fin 4⊕Fin 5) ℝ
/-- Actual selected normal-minus-spacelike Ricci derivative sector.
B=diag(c I4,l/2), matched 6c+Tr l=0 from Einstein warp trace.
Rows and second-jet trace are explicit sparse normal-coordinate inputs. -/
theorem actual_normal_EH(c cd:ℝ)(l:M5)(measure:6*c+l.trace=0)(A Ad Bd:Slice)(i:Fin 4)
 (row:∀j,A (.inl i) j=if j=Sum.inl i then -c else 0)
 (col:∀j,A j (.inl i)=if j=Sum.inl i then -c else 0)
 (diagAd:Ad (.inl i) (.inl i)= -cd)(trd:Bd.trace=cd):
 ric c cd A (sliceB (4*c) l) Ad Bd none none-ric c cd A (sliceB (4*c) l) Ad Bd (some (.inl i)) (some (.inl i))=ehK l:=by
 have Btr:(sliceB (4*c) l).trace=c:=by rw [measured_slice_trace (4*c) l (by linarith)];ring
 have Bd0:sliceB (4*c) l (.inl i) (.inl i)=c:=by simp [sliceB,Matrix.smul_apply,smul_eq_mul] <;>ring
 rw [actual_normal_difference c cd A _ Ad Bd (.inl i) row col Bd0 diagAd Btr trd,actual_slice_norm]
 unfold ehK
 have H:c= -l.trace/6:=by linarith
 rw [H];ring
def ehMix(l v:M5):ℝ:=ehK (l+v)-ehK l-ehK v
lemma actual_eh_cross(l v:M5):ehMix l v= -(l*v).trace/2-l.trace*v.trace/6:=by
 have E:((l+v)*(l+v)).trace=(l*l).trace+2*(l*v).trace+(v*v).trace:=by
   rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
   simp only [Matrix.trace_add,Matrix.trace_mul_comm v l];ring
 unfold ehMix ehK;rw [E,Matrix.trace_add];ring
def lT(q:ℝ)(s:M5):M5:=(-q)•(1:M5)-(2:ℝ)•s
def lX(m:ℝ)(p:M5):M5:=(m/4)•(1:M5)-p
/-- Actual arbitrary tangent logarithmic velocity traces, no simultaneous
diagonalization of these two tangent matrices (they needn't commute). -/
theorem actual_EH_mix(q m:ℝ)(s p:M5)(hs:s.trace= -q)(hp:p.trace=2*m):
 ehMix (lT q s) (lX m p)= -q*m-(s*p).trace:=by
 rw [actual_eh_cross];unfold lT lX
 simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,hs,hp]
 norm_num <;>ring
#print axioms actual_slice_norm
#print axioms actual_normal_EH
#print axioms actual_eh_cross
#print axioms actual_EH_mix
end AdS5CFT4.Moduli.ChiralNonroundGeneralEH
