import AdS5CFT4.Gauge.TensorMomentumFixedResponse
import AdS5CFT4.Gauge.ShearComplexDirichletUnique
/-! Genuine normalized Dirichlet uniqueness for every real k in the open
retarded half-plane. The common UV power coefficients are labeled by
the effective squared momentum, while the work positivity uses the
actual thermal finite-k equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology ComplexConjugate
theorem canonicalK_sub {k:ℝ} {q:ℂ} {U V:ℝ→UP} (A:Solves q k U) (B:Solves q k V):
    Solves q k (fun s:ℝ=>U s-V s):=by
  intro s p;apply ((A s p).sub (B s p)).congr_deriv
  unfold canonicalRow;ext1 <;>simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] <;>ring
theorem tensor_dirichlet_unique {k:ℝ} {q e:ℂ} (h:0<q.re) {U V:ℝ→UP}
    (A:Solves q k U) (B:Solves q k V) (u:BoundaryDataC e U) (v:BoundaryDataC e V):
    ∀s∈exterior,U s=V s:=by
  let W:=fun s:ℝ=>U s-V s
  have H:=canonicalK_sub A B
  have F:=u.1.sub v.1;have J:=u.2.1.sub v.2.1
  simp only [sub_self] at F J
  have F' : Tendsto (fun s:ℝ=>(W s).1/(s:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 0):=F.congr (fun s:ℝ=>by
    unfold W;simp only [Pi.sub_apply,Prod.fst_sub];ring)
  have J' : Tendsto (fun s:ℝ=>(s:ℂ)^2*(W s).2) (𝓝[>] (0:ℝ)) (𝓝 0):=J.congr (fun s:ℝ=>by
    unfold W;simp only [Pi.sub_apply,Prod.snd_sub];ring)
  have uv:Tendsto (fun s:ℝ=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have D:=(continuous_conj.continuousAt.tendsto.comp F').mul J'
    simp only [map_zero,mul_zero] at D
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin] with s (p:0<s)
    unfold workC;simp only [Function.comp_apply,map_div₀,map_pow,Complex.conj_ofReal]
    field_simp [ofReal_ne_zero.mpr p.ne']
  have f:=u.2.2.1.sub v.2.2.1
  have j:=u.2.2.2.sub v.2.2.2
  simp only [sub_self] at f j
  have ir:Tendsto (fun s:ℝ=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have D:=(continuous_conj.continuousAt.tendsto.comp f).mul j
    simp only [map_zero,mul_zero] at D;exact D
  intro s p;exact sub_eq_zero.mp (no_growing_tensor h H uv ir s p)
#print axioms tensor_dirichlet_unique
end AdS5CFT4.Gauge.TensorMomentum

