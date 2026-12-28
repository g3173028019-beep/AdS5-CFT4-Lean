import AdS5CFT4.Protected.GravitonBoundaryShift
/-! # Independent bulk canonical stress agrees with the BF scalar dilation Ward identity
Use the traceless Brown--York radial momentum of the flat AdS boundary.
The lower-endpoint sign follows W=−S_E. The two independent EH factors
8πG/L³ in the sourced field and L³/(16πG) in the measured response are
retained until the final identification. The scalar measure q is fixed by
the log-source flux, not by a three-point fit. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
open scoped Topology
def traceFree (f:J→J→ℝ) (i j:J):=f i j-MaxwellSource.eta i j*(∑ k:J,f k k)/4
def adm (z:ℝ) (u a b:E4) (i j:J):=
  deriv (fun t=>component t u a b i.succ j.succ) z/z^3-
  deriv (fun t=>component z (u+step i t) a b 0 j.succ) 0/z^3-
  deriv (fun t=>component z (u+step j t) a b 0 i.succ) 0/z^3
def normalized (L G z:ℝ) (u a b:E4) (i j:J):=
  (L^3/(16*π*G))*(8*π*G/L^3)*BF.normC^2*traceFree (adm z u a b) i j
theorem true_adm {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (i j:J):
    Tendsto (fun z=>adm z u a b i j) (𝓝[>] 0) (𝓝 (4*F 0 u a b i j)):=by
  simpa only [adm,Pi.sub_def,sub_zero] using ((true_radial ua ub ab i j).sub (genuine_shift ua ub ab i j)).sub (genuine_shift ua ub ab j i)
lemma readout (u a b:E4) (i j:J):F 0 u a b i j=
    -(4/3:ℝ)*StressScalar.W u a b*StressScalar.D u a b i*StressScalar.D u a b j:=by
  simp [F,W,X,slot,StressScalar.W,StressScalar.D,StressScalar.q,StressScalar.A]
theorem trace_free_raw {u a b:E4} (ua:u≠a) (ub:u≠b) (i j:J):
    traceFree (fun k l=>4*F 0 u a b k l) i j=StressScalar.tensor (-16/3) u a b i j:=by
  have e (k:J):4*F 0 u a b k k=(-(16/3:ℝ)*StressScalar.W u a b)*(StressScalar.D u a b k)^2:=by rw [readout];ring
  unfold traceFree StressScalar.tensor;simp_rw [e,←Finset.mul_sum,StressScalar.norm_D ua ub,readout];ring
theorem holographic_OOT {L G:ℝ} (hL:0<L) (hG:0<G) {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (i j:J):
    Tendsto (fun z=>normalized L G z u a b i j) (𝓝[>] 0)
      (𝓝 (StressScalar.tensor (-(4*BF.normC)/(3*π^2)) u a b i j)):=by
  have V:=fun k l=>true_adm ua ub ab k l
  have T:Tendsto (fun z=>∑ k:J,adm z u a b k k) (𝓝[>] 0) (𝓝 (∑ k:J,4*F 0 u a b k k)):=tendsto_finsetSum _ (fun k _=>V k k)
  have Q:Tendsto (fun z=>traceFree (adm z u a b) i j) (𝓝[>] 0) (𝓝 (traceFree (fun k l=>4*F 0 u a b k l) i j)):=(V i j).sub ((T.const_mul (MaxwellSource.eta i j)).div_const 4)
  have H:=Q.const_mul ((L^3/(16*π*G))*(8*π*G/L^3)*BF.normC^2)
  rw [trace_free_raw ua ub] at H
  have E:((L^3/(16*π*G))*(8*π*G/L^3)*BF.normC^2)*StressScalar.tensor (-16/3) u a b i j=StressScalar.tensor (-(4*BF.normC)/(3*π^2)) u a b i j:=by
    unfold BF.normC StressScalar.tensor;field_simp [hL.ne',hG.ne',pi_ne_zero] <;> ring
  rw [E] at H;exact H
theorem bulk_dilation {a b:E4} (ab:a≠b):
    Tendsto (StressScalar.sphereRead (-(4*BF.normC)/(3*π^2)) a b) (𝓝[>] 0) (𝓝 (-2*BF.normC/(dist a b)^4)):=by
  apply (StressScalar.dilation_ward_iff _ ab).2;ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.holographic_OOT
#print axioms AdS5CFT4.Protected.Witten.Graviton.bulk_dilation
