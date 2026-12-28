import AdS5CFT4.Gauge.STULongStaticMatter
/-! Trace-reversed matter to true radial Einstein constraint,
with the original inverse metric variation explicitly included. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def radStress(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(ε:ℝ)(a c:N):ℝ:=
  coordStress (radialBg P) (radialPert M W V0) (staticG M) ε a c
def axionChargeSquare(P:RadialMatter):ℝ:=∑i:N,Y P.B (P.x i)*P.q i^2/2
theorem base_src_tt(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    radStress M W P V0 0 0 0=M.A*totalU P:=by
  rw [radStress,actual_coord_stress]
  norm_num [radialBg,radialPert,er,eZ,staticH,staticG,totalU];ring
theorem base_src_zz(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    radStress M W P V0 0 2 2=axionChargeSquare P-M.C*totalU P:=by
  rw [radStress,actual_coord_stress]
  norm_num [radialBg,radialPert,er,eZ,staticH,staticG,totalU,axionChargeSquare,Fin.sum_univ_three]
  <;>ring
theorem base_src_tz(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    radStress M W P V0 0 0 2=0∧radStress M W P V0 0 2 0=0:=by
  constructor <;> rw [radStress,actual_coord_stress] <;> norm_num [radialBg,radialPert,er,eZ,staticH,staticG]
def pathSourceRR(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(ε:ℝ):ℝ:=
  radStress M W P V0 ε 1 1-M.D/2*(∑a:N,∑c:N,staticInv M W ε a c*radStress M W P V0 ε a c)
def δSourceRR(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):ℝ:=
  src M W P V0 1 1-M.D/2*(∑a:N,∑c:N,(staticInvVar M W a c*radStress M W P V0 0 a c+
      staticJ M a c*src M W P V0 a c))
theorem radStress_jet(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(a c:N):
    HasDerivAt (fun ε=>radStress M W P V0 ε a c) (src M W P V0 a c) 0:=
  coord_stress_jet (radialBg P) (radialPert M W V0) (staticG M) a c
theorem actual_sourceRR_jet(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    HasDerivAt (pathSourceRR M W P V0) (δSourceRR M W P V0) 0:=by
  have E (a c:N):HasDerivAt (fun ε=>staticInv M W ε a c*radStress M W P V0 ε a c)
      (staticInvVar M W a c*radStress M W P V0 0 a c+staticJ M a c*src M W P V0 a c) 0:=by
    apply ((static_inverse_jet M W a c).mul (radStress_jet M W P V0 a c)).congr_deriv
    rw [static_inverse_value] <;>ring
  have F (a:N):HasDerivAt (fun ε=>∑c:N,staticInv M W ε a c*radStress M W P V0 ε a c)
      (∑c:N,(staticInvVar M W a c*radStress M W P V0 0 a c+staticJ M a c*src M W P V0 a c)) 0:=
    HasDerivAt.fun_sum (fun c _=>E a c)
  exact (radStress_jet M W P V0 1 1).sub ((HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>F a)).const_mul (M.D/2))
theorem true_matter_Hamiltonian(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    δSourceRR M W P V0=6*P.Bp*V0.b 1+
      (∑i:N,P.xp i*V0.x i 1)/2+M.D/2*δU P V0-M.D/(2*M.C)*(δQ P V0-axionChargeSquare P*W.zz):=by
  have T:=base_src_tz M W P V0
  unfold δSourceRR
  norm_num [staticInvVar,staticJ,Fin.sum_univ_three]
  rw [base_src_tt,base_src_zz,T.1,T.2,src_tt,src_zz,src_rr]
  simp only [Fin.sum_univ_three]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
#print axioms actual_sourceRR_jet
#print axioms true_matter_Hamiltonian
end AdS5CFT4.Gauge.STULongDual
