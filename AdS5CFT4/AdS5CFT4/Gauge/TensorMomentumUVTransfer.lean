import AdS5CFT4.Gauge.TensorMomentumUVLimits
/-! The original nonzero-k physical UV canonical basis has determinant
4: the radial equation's Wronskian is conserved and the true
normalizable/source asymptotics fix its value. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
attribute [local irreducible] uvDataK uTensorC uCanonC
def uvVectorK (q:ℂ) (k:ℝ) (B:Band) (u:ℝ) (W:UP):UP:=
   ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*W.2,
   (B.a:ℂ)*(q^2/(black (us B u):ℂ)+(k:ℂ)^2)/(us B u:ℂ)^3*W.1)
def uvSolvesK (q:ℂ) (k:ℝ) (B:Band) (W:ℝ→UP):Prop:=∀u∈Ioo (0:ℝ) 1,HasDerivAt W (uvVectorK q k B u (W u)) u
theorem uvPairK_d {ω q:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B src vev) V) (eff:ω^2=q^2+(k:ℂ)^2):
    uvSolvesK q k B (uvPairC ω B src V):=by
  intro u hu
  exact (uTensorK_canonical_d L hu).prodMk (uCanonK_d L eff hu)
theorem vector_linearK (q:ℂ) (k:ℝ) (B:Band) (u:ℝ) (a b:ℂ) (W Z:UP):
    uvVectorK q k B u (a•W+b•Z)=a•uvVectorK q k B u W+b•uvVectorK q k B u Z:=by
  unfold uvVectorK;ext1 <;>simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem uvLinearK {q:ℂ} {k:ℝ} {B:Band} {W Z:ℝ→UP} (a b:ℂ) (H:uvSolvesK q k B W) (K:uvSolvesK q k B Z):
    uvSolvesK q k B (fun t=>a•W t+b•Z t):=by
  intro u hu;rw [vector_linearK]
  exact ((H u hu).const_smul a).add ((K u hu).const_smul b)
private theorem d_fst {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).1) v.1 u:=by simpa using D.hasFDerivAt.fst.hasDerivAt
private theorem d_snd {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).2) v.2 u:=by simpa using D.hasFDerivAt.snd.hasDerivAt
theorem wronskian_dK {q:ℂ} {k:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolvesK q k B W) (K:uvSolvesK q k B Z)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):HasDerivAt (fun t=>uvDet (W t) (Z t)) 0 u:=by
  have a:=H u h;have b:=K u h
  apply (((d_fst a).mul (d_snd b)).sub ((d_snd a).mul (d_fst b))).congr_deriv
  unfold uvVectorK;ring
theorem wronskian_constK {q:ℂ} {k:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolvesK q k B W) (K:uvSolvesK q k B Z)
    (CW:∀u:ℝ,0<u→ContinuousAt W u) (CZ:∀u:ℝ,0<u→ContinuousAt Z u)
    {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):uvDet (W x) (Z x)=uvDet (W 1) (Z 1):=by
  have C:ContinuousOn (fun t=>uvDet (W t) (Z t)) (Icc x 1):=by
    intro t ht;have a:=CW t (hx.1.trans_le ht.1);have b:=CZ t (hx.1.trans_le ht.1)
    exact ((a.fst.mul b.snd).sub (a.snd.mul b.fst)).continuousWithinAt
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 C
       (fun t ht=>wronskian_dK H K ⟨hx.1.trans ht.1,ht.2⟩) (intervalIntegrable_const (c:=(0:ℂ)))
  have q:uvDet (W 1) (Z 1)-uvDet (W x) (Z x)=0:=by simpa using E.symm
  exact (sub_eq_zero.mp q).symm
set_option maxHeartbeats 350000 in
theorem uv_basis_detK {ω q:ℂ} {k:ℝ} {B:Band} {S N:X} (A:Law 4 (uvDataK ω k B 1 0) S) (D:Law 4 (uvDataK ω k B 0 1) N) (eff:ω^2=q^2+(k:ℂ)^2):
    uvDet (uvPairC ω B 1 S 1) (uvPairC ω B 0 N 1)=4:=by
  have P:=uTensorC_limit ω B 1 S
  have Q:=normalCanon_limitK D;simp only [mul_one] at Q
  have R:=normal4_limitK D
  have J:=uCanonK2_limit A
  have V: Tendsto (fun t=>uTensorC ω B 0 N t*uCanonC ω B 1 S t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have e:=(((us_limit B).pow 2).mul R).mul J
    simp only [zero_pow (by decide:2≠0),zero_mul] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
    field_simp [ofReal_ne_zero.mpr (us_pos B h).ne'] <;>ring
  have F: Tendsto (fun t=>uvDet (uvPairC ω B 1 S t) (uvPairC ω B 0 N t)) (𝓝[>] (0:ℝ)) (𝓝 4):=by
    unfold uvDet uvPairC
    simpa only [one_mul,sub_zero,mul_comm] using (P.mul Q).sub V
  have E:∀ᶠ t:ℝ in 𝓝[>] 0,uvDet (uvPairC ω B 1 S t) (uvPairC ω B 0 N t)=uvDet (uvPairC ω B 1 S 1) (uvPairC ω B 0 N 1):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t ht h1
    exact wronskian_constK (uvPairK_d A eff) (uvPairK_d D eff) (fun _=>uvPairC_contAt ω B 1 S) (fun _=>uvPairC_contAt ω B 0 N) ⟨ht,h1.le⟩
  exact tendsto_nhds_unique tendsto_const_nhds (F.congr' E)
#print axioms uv_basis_detK
end AdS5CFT4.Gauge.TensorMomentum
