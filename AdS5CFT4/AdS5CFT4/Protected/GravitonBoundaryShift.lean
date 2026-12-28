import AdS5CFT4.Protected.GravitonAsymptotic
/-! # The genuine radial ADM shift does not contaminate the measured OOT tensor
The graviton is not assumed in Fefferman--Graham gauge. The actual mixed
metric components are differentiated in each transverse Cartesian direction
before the z⁻³ canonical flux limit is taken. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
open scoped Topology
private def lineK (k i:J) (u a b:E4) (x:ℝ×ℝ):=shiftF x.1 (u+step k x.2) a b i
private lemma lineSmooth (k i:J) {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (z:ℝ):
    ContDiffAt ℝ 1 (lineK k i u a b) (z,0):=by
  let den:=fun a:E4=>fun x:ℝ×ℝ=>x.1^2+(dist u a^2+2*(u k-a k)*x.2+x.2^2)
  have A:den a (z,0)≠0:=by simpa [den,slot] using (slot_pos ua z).ne'
  have B:den b (z,0)≠0:=by simpa [den,slot] using (slot_pos ub z).ne'
  have U:dist a b^2*den a (z,0)*den b (z,0)≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (dist_pos.mpr ab).ne') A) B
  have M (a:E4):ContDiffAt ℝ 1 (den a) (z,0):=by unfold den;fun_prop
  have E (x:ℝ): (u+step k x) i=u i+(MaxwellSource.eta k i)*x:=by
    by_cases h:k=i <;> simp [h,step,PiLp.add_apply,EuclideanSpace.single,PiLp.single_apply,MaxwellSource.eta,Ne.symm]
  unfold lineK shiftF W X Y slot;simp_rw [step_dist,E]
  change ContDiffAt ℝ 1 (fun x:ℝ×ℝ=> -(4/3:ℝ)*(1/(dist a b^2*den a x*den b x))*
    ((den a x)⁻¹-(den b x)⁻¹)*((u i+MaxwellSource.eta k i*x.2-a i)/den a x-(u i+MaxwellSource.eta k i*x.2-b i)/den b x)) (z,0)
  fun_prop (disch:=assumption)
private lemma normalShiftContinuous (k i:J) {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b):
    ContinuousAt (fun z=>deriv (fun t=>shiftF z (u+step k t) a b i) 0) 0:=by
  let L:=lineK k i u a b
  have R (z:ℝ):ContDiffAt ℝ 1 L (z,0):=lineSmooth k i ua ub ab z
  have E (z:ℝ):deriv (fun s=>shiftF z (u+step k s) a b i) 0=(fderiv ℝ L (z,0)) ((0,1):ℝ×ℝ):=by
    have H:HasDerivAt (fun s:ℝ=>(z,s)) ((0,1):ℝ×ℝ) 0:=(hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id 0)
    exact (((R z).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 H).deriv
  simp_rw [E]
  have H:ContinuousAt (fun z:ℝ=>fderiv ℝ L (z,0)) 0:=((R 0).fderiv_right (m:=0) (by norm_num)).continuousAt.comp (f:=fun z:ℝ=>(z,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const)
  fun_prop (disch:=assumption)
theorem genuine_shift {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (k i:J):
    Tendsto (fun z:ℝ=>deriv (fun t=>component z (u+step k t) a b 0 i.succ) 0/z^3)
      (𝓝[>] 0) (𝓝 0):=by
  let f:=fun z:ℝ=>deriv (fun t=>shiftF z (u+step k t) a b i) 0
  have L:Tendsto (fun z:ℝ=>z^2*f z) (𝓝[>] 0) (𝓝 ((0:ℝ)^2*f 0)):=
    (((continuousAt_id.pow 2).mul (normalShiftContinuous k i ua ub ab)).tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_pow (by decide:(2:ℕ)≠0),zero_mul] at L;apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz;change 0<z at hz
  simp_rw [comp_mix];rw [deriv_const_mul_field];unfold f;field_simp [hz.ne'] <;> ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.genuine_shift
