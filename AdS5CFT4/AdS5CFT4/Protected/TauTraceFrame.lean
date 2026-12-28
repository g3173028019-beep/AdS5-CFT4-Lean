import AdS5CFT4.Localization.JanusGaugeFrame
import AdS5CFT4.Protected.GauginoSUFree
/-! Actual traceless Hermitian colour frame for the marginal gauge
trace. Reuse the independently measured S4 real matrix subspace,
polarize its exact squared trace, then choose a real orthonormal
basis and rescale each generator to tr(TaTb)=δab/2. This supplies
an actual realization of the finite adjoint indices used in Wick. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Localization.JanusGaugeFrame
open Finset Matrix Complex Real
open scoped BigOperators RealInnerProductSpace
lemma material_add{N:ℕ}(u v:SU N):matrix (u+v)=matrix u+matrix v:=by
 ext i j
 change matrix (u+v) i j=matrix u i j+matrix v i j
 unfold matrix
 simp only [Matrix.add_apply,Submodule.coe_add,PiLp.add_apply,Complex.ofReal_add]
 split_ifs <;>ring
lemma material_pair{N:ℕ}(u v:SU N):
 ((matrix u)*(matrix v)).trace=((inner ℝ u v:ℝ):ℂ):=by
 have H:=trace_square (u+v)
 rw [material_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,trace_square u,trace_square v,Matrix.trace_mul_comm (matrix v) (matrix u),norm_add_sq_real] at H
 push_cast at H ⊢
 linear_combination H/2
abbrev SUIndex(N:ℕ):=Fin (Module.finrank ℝ (SU N))
def generator(N:ℕ)(i:SUIndex N):Matrix (Fin N) (Fin N) ℂ:=
 s • matrix ((stdOrthonormalBasis ℝ (SU N)) i)
theorem generator_trace(N:ℕ)(i j:SUIndex N):
 ((generator N i)*(generator N j)).trace=if i=j then (1/2:ℂ) else 0:=by
 classical
 unfold generator
 rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,material_pair]
 have H:=orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (SU N)).orthonormal i j
 rw [H]
 by_cases e:i=j <;>simp [e,smul_eq_mul,←mul_assoc,s2] <;>ring
theorem actual_colour_rank{N:ℕ}(hN:0<N):Fintype.card (SUIndex N)=AdS5CFT4.Gauge.Anomaly.adjointDim N:=by
 rw [Fintype.card_fin,dimension hN]
 have H:=AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hN
 omega
def colourPacket(N:ℕ)(f:SUIndex N→ℂ):Matrix (Fin N) (Fin N) ℂ:=
 ∑i:SUIndex N,f i • generator N i
theorem trace_actual_packet(N:ℕ)(f g:SUIndex N→ℂ):
 ((colourPacket N f)*(colourPacket N g)).trace=(∑i:SUIndex N,f i*g i)/2:=by
 classical
 unfold colourPacket
 simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,generator_trace]
 have E(i:SUIndex N):(∑j:SUIndex N,f i*(g j*(if i=j then (1/2:ℂ) else 0)))=f i*g i/2:=by
   rw [sum_eq_single i]
   · simp;ring
   · intro j hj h;simp [Ne.symm h]
   · simp
 calc
  _=∑i:SUIndex N,∑j:SUIndex N,f i*(g j*(if i=j then (1/2:ℂ) else 0)):=by
   apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;by_cases h:i=j <;>simp [h,eq_comm] <;>ring
  _=_:=by simp_rw [E];rw [sum_div]
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.generator_trace
#print axioms AdS5CFT4.Protected.Tau.actual_colour_rank
#print axioms AdS5CFT4.Protected.Tau.trace_actual_packet
