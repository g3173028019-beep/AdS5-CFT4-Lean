import AdS5CFT4.Gauge.ShearEuclUVLimits
import AdS5CFT4.Gauge.ShearRealUVTransfer
/-! Exact Euclidean UV transfer; the two real canonical basis vectors
are linearly independent because the original Wronskian equals 4. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
attribute [local irreducible] uvDataE uTensorE uCanonE
def uvPairE (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):UP:=(uTensorE ω B src V u,uCanonE ω B src V u)
def uvVectorE (ω:ℝ) (B:Band) (u:ℝ) (W:UP):UP:=
   ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*W.2,
   (B.a:ℂ)*(ω:ℂ)^2/((black (us B u):ℂ)*(us B u:ℂ)^3)*W.1)
def uvSolvesE (ω:ℝ) (B:Band) (W:ℝ→UP):Prop:=∀u∈Ioo (0:ℝ) 1,HasDerivAt W (uvVectorE ω B u (W u)) u
theorem uvPairE_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataE ω B src vev) V):
    uvSolvesE ω B (uvPairE ω B src V):=by
  intro u hu
  exact (uTensorE_canonical_d L hu).prodMk (uCanonE_d L hu)
theorem uvPairE_contAt (ω:ℝ) (B:Band) (src:ℂ) (V:X) {u:ℝ} (h:0<u):
    ContinuousAt (uvPairE ω B src V) u:=(uTensorE_cont ω B src V).continuousAt.prodMk (uCanonE_contAt ω B src V h)
theorem vector_linearE (ω:ℝ) (B:Band) (u:ℝ) (a b:ℂ) (W Z:UP):
    uvVectorE ω B u (a•W+b•Z)=a•uvVectorE ω B u W+b•uvVectorE ω B u Z:=by
  unfold uvVectorE;ext1 <;>simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem uvLinearE {ω:ℝ} {B:Band} {W Z:ℝ→UP} (a b:ℂ) (H:uvSolvesE ω B W) (K:uvSolvesE ω B Z):
    uvSolvesE ω B (fun t=>a•W t+b•Z t):=by
  intro u hu;rw [vector_linearE]
  exact ((H u hu).const_smul a).add ((K u hu).const_smul b)
private theorem d_fst {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).1) v.1 u:=by simpa using D.hasFDerivAt.fst.hasDerivAt
private theorem d_snd {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).2) v.2 u:=by simpa using D.hasFDerivAt.snd.hasDerivAt
theorem wronskian_dE {ω:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolvesE ω B W) (K:uvSolvesE ω B Z)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):HasDerivAt (fun t=>uvDet (W t) (Z t)) 0 u:=by
  have a:=H u h;have b:=K u h
  apply (((d_fst a).mul (d_snd b)).sub ((d_snd a).mul (d_fst b))).congr_deriv
  unfold uvVectorE;ring
theorem wronskian_constE {ω:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolvesE ω B W) (K:uvSolvesE ω B Z)
    (CW:∀u:ℝ,0<u→ContinuousAt W u) (CZ:∀u:ℝ,0<u→ContinuousAt Z u)
    {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):uvDet (W x) (Z x)=uvDet (W 1) (Z 1):=by
  have C:ContinuousOn (fun t=>uvDet (W t) (Z t)) (Icc x 1):=by
    intro t ht;have a:=CW t (hx.1.trans_le ht.1);have b:=CZ t (hx.1.trans_le ht.1)
    exact ((a.fst.mul b.snd).sub (a.snd.mul b.fst)).continuousWithinAt
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 C
       (fun t ht=>wronskian_dE H K ⟨hx.1.trans ht.1,ht.2⟩) (intervalIntegrable_const (c:=(0:ℂ)))
  have q:uvDet (W 1) (Z 1)-uvDet (W x) (Z x)=0:=by simpa using E.symm
  exact (sub_eq_zero.mp q).symm
set_option maxHeartbeats 350000 in
theorem uv_basis_detE {ω:ℝ} {B:Band} {S N:X} (A:Law 4 (uvDataE ω B 1 0) S) (D:Law 4 (uvDataE ω B 0 1) N):
    uvDet (uvPairE ω B 1 S 1) (uvPairE ω B 0 N 1)=4:=by
  have P:=uTensorE_limit ω B 1 S
  have Q:=normalCanon_limitE D;simp only [mul_one] at Q
  have R:=normal4_limitE D
  have J:=uCanonE2_limit A
  have V: Tendsto (fun t=>uTensorE ω B 0 N t*uCanonE ω B 1 S t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have e:=(((us_limit B).pow 2).mul R).mul J
    simp only [zero_pow (by decide:2≠0),zero_mul] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
    field_simp [ofReal_ne_zero.mpr (us_pos B h).ne'] <;>ring
  have F: Tendsto (fun t=>uvDet (uvPairE ω B 1 S t) (uvPairE ω B 0 N t)) (𝓝[>] (0:ℝ)) (𝓝 4):=by
    unfold uvDet uvPairE
    simpa only [one_mul,sub_zero,mul_comm] using (P.mul Q).sub V
  have E:∀ᶠ t:ℝ in 𝓝[>] 0,uvDet (uvPairE ω B 1 S t) (uvPairE ω B 0 N t)=uvDet (uvPairE ω B 1 S 1) (uvPairE ω B 0 N 1):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t ht h1
    exact wronskian_constE (uvPairE_d A) (uvPairE_d D) (fun _=>uvPairE_contAt ω B 1 S) (fun _=>uvPairE_contAt ω B 0 N) ⟨ht,h1.le⟩
  exact tendsto_nhds_unique tendsto_const_nhds (F.congr' E)
#print axioms uv_basis_detE
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
