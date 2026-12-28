import AdS5CFT4.Gauge.STULongFuchsPhysicalResidue
/-! No extra analytic residue directions in the selected
ingoing static-gauge representation: the six matter horizon
values uniquely determine the entire fifteen-component
kernel, because the true metric shifted matrix is invertible
already at m=ν. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Matrix Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem hor_kernel_zero_matter(J:HorCoeff)(s k ν:ℂ)(a:State15)
    (na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0)(E:J.α=1)(EL:J.ell=1)
    (EQ:∀i:N,J.ellq i=1)(F:J.D*s^2/J.A=ν^2)(vp:0<ν.re)
    (H:horRHS J 0 s k ν a=0)(V:∀i:Fin 6,a (valIndex i)=0):a=0:=by
  have K(i:Fin 6):a (valIndex i)=0∧a (velIndex i)=0:=by
    have T:=congrFun H (valIndex i)
    rw [(indicial_matter_pair J s k ν EL EQ F a i).1,V i] at T
    exact ⟨V i,by simpa using T⟩
  have B0:=K 0;have B1:=K 1;have B2:=K 2
  have B3:=K 3;have B4:=K 4;have B5:=K 5
  norm_num [valIndex,velIndex] at B0 B1 B2 B3 B4 B5
  have T(i:Fin 15):horRHS J 0 s k ν a i=0*a i:=by rw [H];simp
  have H0:shiftMetric J s (Complex.I*k) ν *ᵥ metVec a=horMatterAtH J (stateFields s k a):=by
    simpa only [add_zero] using (hor_metric_eigen_iff J s k ν 0 a na nc nd E).mp ⟨T 0,T 1,T 2⟩
  have Z:horMatterAtH J (stateFields s k a)=0:=by
    funext i
    fin_cases i <;>norm_num [horMatterAtH,horUForce,horQForce,stateFields,Fin.sum_univ_three,
      B0.1,B0.2,B1.1,B1.2,B2.1,B2.2,B3.1,B3.2,B4.1,B4.2,B5.1,B5.2]
  rw [Z] at H0
  have M:metVec a=0:=mulVec_injective_of_det_ne_zero (shift_nonzero J s (Complex.I*k) ν na nc E nd vp)
    (H0.trans (mulVec_zero _).symm)
  have C0:=congrFun M (0:N);have C1:=congrFun M (1:N);have C2:=congrFun M (2:N)
  norm_num [metVec] at C0 C1 C2
  funext i
  fin_cases i
  · exact C0
  · exact C1
  · exact C2
  · exact B0.1
  · exact B0.2
  · exact B1.1
  · exact B1.2
  · exact B2.1
  · exact B2.2
  · exact B3.1
  · exact B3.2
  · exact B4.1
  · exact B4.2
  · exact B5.1
  · exact B5.2
def seedRead(a:State15):Fin 6→ℂ:=fun i=>a (valIndex i)
theorem physical_seed_read(Q:Charge)(h:ℝ)(s k:ℂ)(a:Fin 6→ℂ):seedRead (physicalSeed Q h s k a)=a:=by
  funext i;exact (seed_values (physicalHor Q h h) s (Complex.I*k) (horNu Q h s) a i).1
theorem physical_kernel_complete{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (a:State15)(H:fuchsOperator Q h s (k:ℂ) h a=0):
    a=physicalSeed Q h s (k:ℂ) (seedRead a):=by
  let b:=physicalSeed Q h s (k:ℂ) (seedRead a)
  have HB:fuchsOperator Q h s (k:ℂ) h b=0:=physical_seed_in_kernel hp qp temp hs hk _
  have H0:fuchsOperator Q h s (k:ℂ) h (a-b)=0:=by rw [map_sub,H,HB,sub_self]
  rw [actual_fuchs_operator_horizon hp qp temp hs hk,physicalFuchs,sub_self,ofReal_zero] at H0
  have E:=horizon_coefficients hp qp temp s
  have V(i:Fin 6):(a-b) (valIndex i)=0:=by
    have T:=congrFun (physical_seed_read Q h s (k:ℂ) (seedRead a)) i
    change b (valIndex i)=a (valIndex i) at T
    simp [Pi.sub_apply,T]
  exact sub_eq_zero.mp (hor_kernel_zero_matter (physicalHor Q h h) s (k:ℂ) (horNu Q h s) (a-b)
    (ofReal_ne_zero.mpr (horizonA_pos hp qp temp).ne') (ofReal_ne_zero.mpr (Ppos hp qp).ne')
    (true_hor_det_nonzero hp qp temp hs hk) E.1 E.2.1 E.2.2.1 E.2.2.2 (horNu_positive hp qp temp hs) H0 V)
#print axioms physical_kernel_complete
end AdS5CFT4.Gauge.STULongDual
