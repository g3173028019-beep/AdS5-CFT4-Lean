import AdS5CFT4.Perturbative.BESVacuumParityKernel

/-! Reconstruct the genuine two parity vacuum fields for Basso
arXiv:1010.5237v2 §3.3, Eq.3.40 and App.B.39–40. From the actual
ordered BES kernel, derive the coupled even/odd physical integral rows
and their normalization. The physical spectral identification is input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real Set Filter
open scoped BoundedContinuousFunction Topology
set_option backward.isDefEq.respectTransparency false

def evenVacuumBCF(g:ℝ):B:=potential (evenKernel g)-(4*g^2)•HtoB (evenKernel g) (physicalH g)
def oddVacuumBCF(g:ℝ):B:=physicalQuotient g-evenVacuumBCF g

theorem evenVacuumBCF_actual(g t:ℝ):evenVacuumBCF g t=vacuumEven g t:=by
  rw [actual_vacuum_even];rfl

theorem oddVacuumBCF_actual(g t:ℝ):oddVacuumBCF g t=vacuumOdd g t:=by
  change physicalQuotient g t-evenVacuumBCF g t=vacuumOdd g t
  rw [evenVacuumBCF_actual]
  unfold vacuumEven vacuumOdd
  ring

theorem evenVacuum_lift(g:ℝ):BtoH (evenVacuumBCF g)=evenForcing g-(4*g^2)•HOp (evenKernel g) (physicalH g):=by
  unfold evenVacuumBCF
  rw [map_sub,map_smul]
  rfl

theorem Happly_smul_read(k:Kernel)(a:ℝ)(f:H)(t:ℝ):Happly k (a•f) t=a*Happly k f t:=by
  exact congrArg (fun b:B=>b t) ((HtoBOp k).map_smul a f)

theorem actual_vacuum_odd_row(g t:ℝ):
    vacuumOdd g t=4*g^2*thermalApply (oddKernel g) (evenVacuumBCF g-oddVacuumBCF g) t:=by
  have E:BtoH (evenVacuumBCF g-oddVacuumBCF g)=
      (2:ℝ)•(evenForcing g-(4*g^2)•HOp (evenKernel g) (physicalH g))-physicalH g:=by
    unfold oddVacuumBCF
    rw [map_sub,map_sub,evenVacuum_lift]
    change _=_
    rw [←show physicalH g=BtoH (physicalQuotient g) by rfl]
    module
  rw [←Happly_BCF,E,Happly_sub,Happly_smul_read,Happly_sub,Happly_smul_read,actual_vacuum_odd]
  unfold vacuumOddRead
  ring

theorem actual_vacuum_even_row(g t:ℝ):
    vacuumEven g t=K0 g t 0-4*g^2*thermalApply (evenKernel g) (physicalQuotient g) t:=by
  rw [←Happly_BCF,actual_vacuum_even]
  rfl

def gammaMinus(g t:ℝ):ℝ:=8*g^2*t*vacuumEven g t
def gammaPlus(g t:ℝ):ℝ:=8*g^2*t*vacuumOdd g t

theorem actual_gamma_sum(g t:ℝ):gammaPlus g t+gammaMinus g t=8*g^2*t*physicalQuotient g t:=by
  unfold gammaPlus gammaMinus vacuumEven vacuumOdd
  ring

theorem actual_gamma_diff(g t:ℝ):gammaPlus g t-gammaMinus g t= -(8*g^2*t*physicalQuotient g (-t)):=by
  unfold gammaPlus gammaMinus vacuumEven vacuumOdd
  ring

theorem gammaMinus_odd_actual(g t:ℝ):gammaMinus g (-t)= -gammaMinus g t:=by
  unfold gammaMinus vacuumEven;rw [neg_neg];ring

theorem gammaPlus_even_actual(g t:ℝ):gammaPlus g (-t)=gammaPlus g t:=by
  unfold gammaPlus vacuumOdd;rw [neg_neg];ring

theorem gammaMinus_endpoint(g:ℝ):
    Tendsto (fun t:ℝ=>gammaMinus g t/t) (𝓝[>] 0) (𝓝 (cusp g/2)):=by
  have C:= (physicalQuotient g).continuous
  have A:Continuous (fun t=>vacuumEven g t):=by
    unfold vacuumEven
    exact (C.add (C.comp continuous_neg)).div_const 2
  have B:= (A.continuousAt (x:=(0:ℝ))).tendsto.const_mul (8*g^2)
  have E:8*g^2*vacuumEven g 0=cusp g/2:=by unfold vacuumEven cusp;norm_num;ring
  rw [E] at B
  apply (B.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t T
  unfold gammaMinus
  field_simp [(show 0<t from T).ne']

#print axioms actual_vacuum_odd_row
#print axioms gammaMinus_endpoint
end AdS5CFT4.Perturbative.BES.Cusp
