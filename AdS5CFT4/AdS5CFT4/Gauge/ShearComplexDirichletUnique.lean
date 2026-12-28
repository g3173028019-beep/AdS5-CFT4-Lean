import AdS5CFT4.Gauge.ShearComplexRenormalized
/-! True complex Dirichlet uniqueness without assuming boundary
analyticity. The difference of two unit-source solutions has zero work
by the common subleading source coefficient and the actual canonical
falloffs. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology ComplexConjugate
def BoundaryDataC (q:ℂ) (W:ℝ→UP):Prop:=
  Tendsto (fun s:ℝ=>((W s).1-1)/(s:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (alphaC q)) ∧
  Tendsto (fun s:ℝ=>(s:ℂ)^2*(W s).2) (𝓝[>] (0:ℝ)) (𝓝 (2*alphaC q)) ∧
  Tendsto (fun s:ℝ=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
  Tendsto (fun s:ℝ=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0)
theorem canonicalC_sub {q:ℂ} {U V:ℝ→UP} (A:SolvesC q U) (B:SolvesC q V):
    SolvesC q (fun s:ℝ=>U s-V s):=by
  intro s p;apply ((A s p).sub (B s p)).congr_deriv
  unfold complexCanonicalRow;ext1 <;>simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] <;>ring
theorem complex_dirichlet_unique {q:ℂ} (h:0<q.re) {U V:ℝ→UP}
    (A:SolvesC q U) (B:SolvesC q V) (u:BoundaryDataC q U) (v:BoundaryDataC q V):
    ∀s∈exterior,U s=V s:=by
  let W:=fun s:ℝ=>U s-V s
  have H:=canonicalC_sub A B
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
  intro s p;exact sub_eq_zero.mp (zero_work_unique h H uv ir s p)
#print axioms complex_dirichlet_unique
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

