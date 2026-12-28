import AdS5CFT4.Moduli.AcceleratedPairEndpoint
import AdS5CFT4.Moduli.SchwingerDiskAction
/-! Finite radial cutoff on the same connected Lorentzian worldsheet.
The original static-gauge action on the right branch supplies the
actual canonical boundary force, independently matched to the
already verified Euclidean Schwinger disk radius. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Matrix
def rightGraph(b t z:ℝ):ℝ:=sqrt (b^2+t^2-z^2)
def dtGraph(b t z:ℝ):ℝ:=t/rightGraph b t z
def dzGraph(b t z:ℝ):ℝ:= -z/rightGraph b t z
lemma graph_pos{b t z:ℝ}(H:0<b^2+t^2-z^2):0<rightGraph b t z:=sqrt_pos.mpr H
lemma graph_sq{b t z:ℝ}(H:0<b^2+t^2-z^2):(rightGraph b t z)^2=b^2+t^2-z^2:=Real.sq_sqrt H.le
theorem true_graph_dt{b t z:ℝ}(H:0<b^2+t^2-z^2):
 HasDerivAt (fun s=>rightGraph b s z) (dtGraph b t z) t:=by
 have A:=(((hasDerivAt_pow 2 t).const_add (b^2)).sub_const (z^2)).sqrt H.ne'
 apply A.congr_deriv
 unfold dtGraph rightGraph
 simp
 field_simp [(sqrt_pos.mpr H).ne']
theorem true_graph_dz{b t z:ℝ}(H:0<b^2+t^2-z^2):
 HasDerivAt (fun s=>rightGraph b t s) (dzGraph b t z) z:=by
 have A:=((hasDerivAt_pow 2 z).const_sub (b^2+t^2)).sqrt H.ne'
 apply A.congr_deriv
 unfold dzGraph rightGraph
 simp
 field_simp [(sqrt_pos.mpr H).ne']
def graphMetric(L z u p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 (L^2/z^2) • !![-1+u^2,u*p;u*p,1+p^2]
def graphDensity(L z u p:ℝ):ℝ:=L^2/z^2*sqrt (1+p^2-u^2)
theorem graph_actual_area(L z u p:ℝ):
 sqrt (-(graphMetric L z u p).det)=graphDensity L z u p:=by
 unfold graphMetric graphDensity
 rw [Matrix.det_smul,Matrix.det_fin_two_of]
 simp
 have E:1+p^2-u^2= -((-1+u^2)*(1+p^2)-u*p*(u*p)):=by ring
 rw [E,←mul_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
lemma graph_root{b t z:ℝ}(hb:0<b)(H:0<b^2+t^2-z^2):
 sqrt (1+(dzGraph b t z)^2-(dtGraph b t z)^2)=b/rightGraph b t z:=by
 have hp:=graph_pos H
 have S:=graph_sq H
 have E:1+(dzGraph b t z)^2-(dtGraph b t z)^2=(b/rightGraph b t z)^2:=by
  unfold dtGraph dzGraph
  field_simp [hp.ne']
  linarith only [S]
 rw [E,sqrt_sq (div_nonneg hb.le hp.le)]
def LorentzDensity(T L z u p:ℝ):ℝ:= -T*graphDensity L z u p
def boundaryMomentum(T L z u p:ℝ):ℝ:= -T*L^2/z^2*p/sqrt (1+p^2-u^2)
theorem actual_boundary_derivative(T L z u p:ℝ)(H:0<1+p^2-u^2):
 HasDerivAt (fun k=>LorentzDensity T L z u k) (boundaryMomentum T L z u p) p:=by
 have A:=(((hasDerivAt_pow 2 p).const_add 1).sub_const (u^2)).sqrt H.ne'
 apply ((A.const_mul (L^2/z^2)).const_mul (-T)).congr_deriv
 unfold boundaryMomentum
 simp
 field_simp [(sqrt_pos.mpr H).ne']
 <;>ring
theorem actual_endpoint_force{T L b t zm:ℝ}(hb:0<b)(zm0:0<zm)(h:zm<b):
 boundaryMomentum T L zm (dtGraph b t zm) (dzGraph b t zm)=SchwingerDisk.Wmass T L zm/b:=by
 have H:0<b^2+t^2-zm^2:=by nlinarith [sq_nonneg t,mul_pos (sub_pos.mpr h) (by linarith:0<b+zm)]
 have hp:=graph_pos H
 rw [boundaryMomentum,graph_root hb H]
 unfold dzGraph SchwingerDisk.Wmass
 field_simp [hb.ne',zm0.ne',hp.ne']
def requiredE(T L b zm:ℝ):ℝ:=SchwingerDisk.Wmass T L zm/b
theorem requiredE_ratio{T L b zm:ℝ}(tp:0<T)(lp:0<L)(zm0:0<zm)(h:zm<b):
 requiredE T L b zm/SchwingerDisk.critical T L zm=zm/b ∧
 0<requiredE T L b zm ∧ requiredE T L b zm<SchwingerDisk.critical T L zm:=by
 have hb:0<b:=zm0.trans h
 have E:requiredE T L b zm/SchwingerDisk.critical T L zm=zm/b:=by
  unfold requiredE SchwingerDisk.Wmass SchwingerDisk.critical
  field_simp [tp.ne',lp.ne',zm0.ne',hb.ne']
 have H:0<SchwingerDisk.critical T L zm:=by unfold SchwingerDisk.critical;positivity
 refine ⟨E,?_,?_⟩
 · unfold requiredE SchwingerDisk.Wmass;positivity
 · apply (div_lt_one H).mp
   rw [E]
   exact (div_lt_one hb).mpr h
theorem actual_disk_continuation_radius{T L b zm:ℝ}(tp:0<T)(lp:0<L)(zm0:0<zm)(h:zm<b):
 SchwingerDisk.starRadius T L zm (requiredE T L b zm)=cutoffRadius b zm:=by
 have hb:0<b:=zm0.trans h
 have E:SchwingerDisk.starU T L zm (requiredE T L b zm)=b/zm:=by
  unfold SchwingerDisk.starU SchwingerDisk.critical requiredE SchwingerDisk.Wmass
  field_simp [tp.ne',lp.ne',zm0.ne',hb.ne']
 have P:0<b^2-zm^2:=by nlinarith [mul_pos (sub_pos.mpr h) (by linarith:0<b+zm)]
 rw [SchwingerDisk.starRadius,E]
 unfold cutoffRadius
 rw [show (b/zm)^2-1=(b^2-zm^2)/zm^2 by field_simp [zm0.ne']]
 rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq zm0.le]
 field_simp [zm0.ne']
#print axioms graph_actual_area
#print axioms true_graph_dt
#print axioms actual_boundary_derivative
#print axioms actual_endpoint_force
#print axioms actual_disk_continuation_radius
end AdS5CFT4.Moduli.AcceleratedPair
