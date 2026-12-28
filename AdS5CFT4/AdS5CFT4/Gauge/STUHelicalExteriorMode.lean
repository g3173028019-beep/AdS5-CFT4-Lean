import AdS5CFT4.Gauge.STUHelicalExteriorBoundary
/-! Actual UV and EF work vanish on the specified source-free
selected branches, so the full four-field reduced physical
equations exclude all growing modes at sufficient high signed k.
This is not a claim about longitudinal scalar perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate
theorem actual_UV_work{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m): Tendsto (workC (canonical Q h hp qp temp m)) (𝓝[>] 0) (𝓝 0):=by
  let M:=canonical Q h hp qp temp m
  have L:=STURCurrentMode.multiplier_uv hp qp temp s
  have Y:Tendsto (fun u=>M.U u 0) (𝓝[>] 0) (𝓝 D.y0):=by simpa [M,canonical] using L.mul D.yJet
  have Z:Tendsto (fun u=>M.J u 0) (𝓝[>] 0) (𝓝 0):=by simpa [M,canonical] using L.mul (metric_UV_mom D)
  have G(i:Fin 3):Tendsto (fun u=>M.U u i.succ) (𝓝[>] 0) (𝓝 0):=by
    simpa [M,canonical] using L.mul (gauge_UV_field D i)
  have J(i:Fin 3):Tendsto (fun u=>M.J u i.succ) (𝓝[>] 0) (𝓝 ((h:ℂ)^2*D.d1 i)):=by
    simpa [M,canonical] using L.mul (gauge_UV_mom D i)
  have S0:Tendsto (fun u=>conj (M.U u 0)*M.J u 0) (𝓝[>] 0) (𝓝 0):=by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp Y).mul Z
  have S(i:Fin 3):Tendsto (fun u=>conj (M.U u i.succ)*M.J u i.succ) (𝓝[>] 0) (𝓝 0):=by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp (G i)).mul (J i)
  have E:=(((S0.add (S 0)).add (S 1)).add (S 2))
  simp only [add_zero] at E
  apply E.congr
  intro u;change _=workC M u
  unfold workC
  norm_num [Fin.sum_univ_succ]
  ring
theorem actual_IR_work{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:IR m)(hs:0<s.re): Tendsto (workC (canonical Q h hp qp temp m)) (𝓝[<] 1) (𝓝 0):=by
  let M:=canonical Q h hp qp temp m
  have L:=STURCurrentMode.multiplier_decay hp qp temp hs
  have U(i:Fin 4):Tendsto (fun u=>M.U u i) (𝓝[<] 1) (𝓝 0):=by
    simpa [M,canonical] using L.mul (D.aJet i)
  have J(i:Fin 4):Tendsto (fun u=>M.J u i) (𝓝[<] 1) (𝓝 0):=by
    simpa [M,canonical] using L.mul (IR_mom D i)
  have S(i:Fin 4):Tendsto (fun u=>conj (M.U u i)*M.J u i) (𝓝[<] 1) (𝓝 0):=by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp (U i)).mul (J i)
  have E:=(((S 0).add (S 1)).add (S 2)).add (S 3)
  simp only [add_zero] at E
  apply E.congr
  intro u;change _=workC M u
  unfold workC
  norm_num [Fin.sum_univ_succ]
  ring
theorem no_growth_physical{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}
    (m:EFMode Q h hp qp temp k s)(hk:k≠0)(high:PhysicalHigh Q h k)
    (hs:0<s.re)(U:UV m)(I:IR m):
    ∀u∈ex,∀i,m.a u i=0:=by
  have X:=no_growth_at_work (canonical Q h hp qp temp m) hk hs
    (high_actual Q h k hp qp temp high) (actual_UV_work U) (actual_IR_work I hs)
  intro u hu i
  have E:STURCurrentMode.multiplier Q h s u*m.a u i=0:=(X u hu i).1
  exact (mul_eq_zero.mp E).resolve_left (STURCurrentMode.multiplier_nonzero Q h s u)
#print axioms no_growth_physical
end AdS5CFT4.Gauge.STUHelicalExterior
