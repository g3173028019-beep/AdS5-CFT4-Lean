import AdS5CFT4.Gauge.STURCurrentModeMetricReconstruction
/-! Zero-frequency uniqueness in the continuation of the
homogeneous dynamical momentum-constraint branch. The charge
conductivity Drude residue used the already solved sourceful
static mode. Here no independent normalizable regular zero
mode can be added. A strictly static thermodynamic perturbation
in a different momentum ensemble need not obey this constraint. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.KIAll (absSq absSq_nonneg absSq_eq_zero)
open scoped Topology BigOperators ComplexConjugate

def staticDensity {Q:Charge}{h:ℝ}(m:Canonical Q h 0)(y:ℝ):ℝ:=
  (∑i:Fin 3,(K Q h y i)⁻¹*absSq (m.J y i))+
    mass Q h y*absSq (overlapC Q (m.U y))
def staticWork {Q:Charge}{h:ℝ}(m:Canonical Q h 0)(y:ℝ):ℝ:=(workC m y).re

theorem actual_static_jet {Q:Charge}{h:ℝ}(m:Canonical Q h 0){y:ℝ}(hy:y∈exterior):
    HasDerivAt (staticWork m) (staticDensity m y) y:=by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (actual_total_jet m hy)).congr_deriv
  unfold staticDensity
  simp [Fin.sum_univ_three,Complex.mul_re,Complex.add_re,pow_two] <;>ring

theorem static_no_momentum {Q:Charge}{h:ℝ}(m:Canonical Q h 0)(hp:0<h)
    (qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (UV:Tendsto (staticWork m) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (staticWork m) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀y∈exterior,∀i:Fin 3,m.J y i=0:=by
  have P(y:ℝ)(hy:y∈exterior)(i:Fin 3):=physical_positive hp qp temp hy i
  have L(y:ℝ)(hy:y∈exterior)(i:Fin 3):0≤(K Q h y i)⁻¹*absSq (m.J y i):=
    mul_nonneg (inv_pos.mpr (P y hy i).1).le (absSq_nonneg _)
  have Z(y:ℝ)(hy:y∈exterior):0≤mass Q h y*absSq (overlapC Q (m.U y)):=
    mul_nonneg (P y hy 0).2.2.le (absSq_nonneg _)
  have pos(y:ℝ)(hy:y∈exterior):0≤staticDensity m y:=
    add_nonneg (Finset.sum_nonneg (fun i _=>L y hy i)) (Z y hy)
  have mono:MonotoneOn (staticWork m) exterior:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun y hy=>(actual_static_jet m hy).continuousAt.continuousWithinAt)
    · intro y hy;rw [isOpen_Ioo.interior_eq] at hy
      exact (actual_static_jet m hy).differentiableAt.differentiableWithinAt
    · intro y hy;rw [isOpen_Ioo.interior_eq] at hy
      rw [(actual_static_jet m hy).deriv];exact pos y hy
  have zeroW(y:ℝ)(hy:y∈exterior):staticWork m y=0:=by
    apply le_antisymm
    · apply ge_of_tendsto IR
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hy.2)] with z hz p
      exact mono hy ⟨hy.1.trans p,hz⟩ p.le
    · apply le_of_tendsto UV
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hy.1)] with z hz p
      exact mono ⟨hz,p.trans hy.2⟩ hy p.le
  intro y hy i
  have E:HasDerivAt (staticWork m) 0 y:=by
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact zeroW z hz
  have R:staticDensity m y=0:=(actual_static_jet m hy).unique E
  unfold staticDensity at R
  have A:0≤∑i:Fin 3,(K Q h y i)⁻¹*absSq (m.J y i):=
    Finset.sum_nonneg (fun j _=>L y hy j)
  have J:(∑i:Fin 3,(K Q h y i)⁻¹*absSq (m.J y i))=0:=by linarith [Z y hy]
  have B:(K Q h y i)⁻¹*absSq (m.J y i)≤∑j:Fin 3,(K Q h y j)⁻¹*absSq (m.J y j):=
    Finset.single_le_sum (fun j _=>L y hy j) (mem_univ i)
  rw [J] at B
  have N:(K Q h y i)⁻¹*absSq (m.J y i)=0:=le_antisymm B (L y hy i)
  exact absSq_eq_zero ((mul_eq_zero.mp N).resolve_left (inv_pos.mpr (P y hy i).1).ne')

theorem static_no_field {Q:Charge}{h:ℝ}(m:Canonical Q h 0)(hp:0<h)
    (qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (UV:Tendsto (staticWork m) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (staticWork m) (𝓝[<] (1:ℝ)) (𝓝 0))
    (F:∀i:Fin 3,Tendsto (fun y=>m.U y i) (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∀y∈exterior,∀i:Fin 3,m.U y i=0:=by
  have J:=static_no_momentum m hp qp temp UV IR
  intro y hy i
  have d:∀z∈exterior,HasDerivAt (fun t=>m.U t i) 0 z:=by
    intro z hz;simpa [J z hz i] using m.uJet z hz i
  have D:DifferentiableOn ℝ (fun t=>m.U t i) exterior:=fun z hz=>(d z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c,C⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected D
    (fun z hz=>(d z hz).deriv)
  have E:Tendsto (fun z=>m.U z i) (𝓝[>] (0:ℝ)) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with z hz z1
    exact (C z ⟨hz,z1⟩).symm
  exact (C y hy).trans (tendsto_nhds_unique E (F i))

theorem physical_static_unique {Q:Charge}{h:ℝ}(m:EFMode Q h 0)(hp:0<h)
    (qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (UV:UVData m)(IR:HorizonData m):
    ∀y∈exterior,∀i:Fin 3,m.a y i=0:=by
  let C:=canonical m hp qp temp
  have U:Tendsto (staticWork C) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    change Tendsto (fun y=>(workC (canonical m hp qp temp) y).re) (𝓝[>] (0:ℝ)) (𝓝 0)
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (UV_work UV hp qp temp)
  have R:Tendsto (workC C) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have H(i:Fin 3):Tendsto (fun y=>C.J y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      have A:=IR_momentum IR qp i
      simp [canonical,C,multiplier] at A ⊢
      exact A
    have B(i:Fin 3):Tendsto (fun y=>C.U y i) (𝓝[<] (1:ℝ)) (𝓝 (IR.aH i)):=by
      simpa [C,canonical,multiplier] using IR.aJet i
    have S(i:Fin 3):Tendsto (fun y=>conj (C.U y i)*C.J y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      simpa using (Complex.continuous_conj.continuousAt.tendsto.comp (B i)).mul (H i)
    have E:=((S 0).add (S 1)).add (S 2)
    simp only [add_zero] at E
    apply E.congr;intro y;unfold workC;norm_num [Fin.sum_univ_three]
  have W:Tendsto (staticWork C) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    change Tendsto (fun y=>(workC C y).re) (𝓝[<] (1:ℝ)) (𝓝 0)
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp R
  have F(i:Fin 3):Tendsto (fun y=>C.U y i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [C,canonical,multiplier] using UV_field UV i
  have E:=static_no_field C hp qp temp U W F
  simpa [C,canonical,multiplier] using E

#print axioms actual_static_jet
#print axioms physical_static_unique
end AdS5CFT4.Gauge.STURCurrentMode
