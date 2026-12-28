import AdS5CFT4.Moduli.D3DistortedWave
import AdS5CFT4.Moduli.D3OutgoingStability
import AdS5CFT4.Moduli.D3NearReduction

/-! The physical full-H Cauchy family with its original
normalization. Rescaling the real Schrödinger wave supplies exactly
the g=x⁴φ variable used by the near-crossover estimate. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
def warp(a x:ℝ):ℂ:=((x^Jost.p:ℝ):ℂ)*phys x (z a x)
def dv(a x:ℝ):ℂ:=((x^Jost.p:ℝ):ℂ)*(momentum x (z a x)+(Jost.p:ℂ)/(x:ℂ)*phys x (z a x))
theorem powerJet {x:ℝ}(hx:0<x):HasDerivAt (fun y:ℝ↦((y^Jost.p:ℝ):ℂ))
    (((x^Jost.p:ℝ):ℂ)*(Jost.p:ℂ)/(x:ℂ)) x :=by
  have j:=(Real.hasDerivAt_rpow_const (p:=Jost.p) (Or.inl hx.ne')).ofReal_comp
  apply j.congr_deriv
  rw [Real.rpow_sub hx,Real.rpow_one];push_cast;ring
theorem djet(a:ℝ){x:ℝ}(hx:0<x):HasDerivAt (warp a) (dv a x) x:=by
  have d:=(powerJet hx).fun_mul (schrodinger a hx).1
  apply d.congr_deriv
  unfold dv;ring
theorem d2jet(a:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (dv a) (3/(x:ℂ)*dv a x-(Near.V a x:ℂ)*warp a x) x :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  obtain ⟨dx,dp⟩:=schrodinger a hx
  have inx:HasDerivAt (fun y:ℝ↦(Jost.p:ℂ)/(y:ℂ)) (-(Jost.p:ℂ)/(x:ℂ)^2) x:=by
    have jo:=(hasDerivAt_const x Jost.p).div (hasDerivAt_id x) hx.ne'
    simpa using jo.ofReal_comp
  apply ((powerJet hx).fun_mul (dp.fun_add (inx.fun_mul dx))).congr_deriv
  unfold dv warp Near.V Dpot Jost.p;push_cast;field_simp;ring
def family(a:ℝ):Near.Data a where
  g:=warp a
  v:=dv a
  d:=fun _ hx↦djet a hx
  dd:=fun _ hx↦d2jet a hx

theorem fixed_data:
    Tendsto (fun a:ℝ↦(family a).g 1) (𝓝[>] 0) (𝓝 ((family 0).g 1)) ∧
    Tendsto (fun a:ℝ↦(family a).v 1) (𝓝[>] 0) (𝓝 ((family 0).v 1)) :=by
  have c0:Continuous (fun q:V2↦((1^Jost.p:ℝ):ℂ)*phys 1 q):=by unfold phys;fun_prop
  have c1:Continuous (fun q:V2↦((1^Jost.p:ℝ):ℂ)*(momentum 1 q+(Jost.p:ℂ)/(1:ℂ)*phys 1 q)):=by unfold phys momentum;fun_prop
  have e(a:ℝ):z a 1=full a 1:=by simp [z]
  constructor
  · change Tendsto (fun a:ℝ↦((1^Jost.p:ℝ):ℂ)*phys 1 (z a 1)) _ (𝓝 (((1^Jost.p:ℝ):ℂ)*phys 1 (z 0 1)))
    simp only [e];exact (c0.tendsto _).comp boundary_limit
  · change Tendsto (fun a:ℝ↦((1^Jost.p:ℝ):ℂ)*(momentum 1 (z a 1)+(Jost.p:ℂ)/1*phys 1 (z a 1))) _
      (𝓝 (((1^Jost.p:ℝ):ℂ)*(momentum 1 (z 0 1)+(Jost.p:ℂ)/1*phys 1 (z 0 1))))
    simp only [e];exact (c1.tendsto _).comp boundary_limit

#print axioms family
#print axioms fixed_data
end AdS5CFT4.Moduli.Absorb.Outer
