import AdS5CFT4.Gauge.ShearRealUVLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Nondegenerate actual UV source-normalizable transfer
Both genuine canonical UV solutions extend to any fixed s=a<1.
Their Wronskian is transported in the original canonical coordinates,
with value 4 from the independent UV coefficient limits. No Dirichlet
source is assumed to be nonzero on the unknown horizon solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ComplexConjugate
attribute [local irreducible] uvData uTensor uCanon
abbrev UP := ℂ × ℂ
def uvPair (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):UP:=(uTensor ω B src V u,uCanon ω B src V u)
def uvVector (ω:ℝ) (B:Band) (u:ℝ) (W:UP):UP:=
   ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*W.2,
   -(B.a:ℂ)*(ω:ℂ)^2/((black (us B u):ℂ)*(us B u:ℂ)^3)*W.1)
def uvSolves (ω:ℝ) (B:Band) (W:ℝ→UP):Prop:=∀u∈Ioo (0:ℝ) 1,HasDerivAt W (uvVector ω B u (W u)) u
theorem uvPair_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V):
    uvSolves ω B (uvPair ω B src V):=by
  intro u hu
  exact (uTensor_canonical_d L hu).prodMk (uCanon_d L hu)
theorem uvPair_contAt (ω:ℝ) (B:Band) (src:ℂ) (V:X) {u:ℝ} (h:0<u):
    ContinuousAt (uvPair ω B src V) u:=(uTensor_cont ω B src V).continuousAt.prodMk (uCanon_contAt ω B src V h)
theorem vector_linear (ω:ℝ) (B:Band) (u:ℝ) (a b:ℂ) (W Z:UP):
    uvVector ω B u (a•W+b•Z)=a•uvVector ω B u W+b•uvVector ω B u Z:=by
  unfold uvVector;ext1 <;>simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem uvLinear {ω:ℝ} {B:Band} {W Z:ℝ→UP} (a b:ℂ) (H:uvSolves ω B W) (K:uvSolves ω B Z):
    uvSolves ω B (fun t=>a•W t+b•Z t):=by
  intro u hu;rw [vector_linear]
  exact ((H u hu).const_smul a).add ((K u hu).const_smul b)
private theorem d_fst {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).1) v.1 u:=by simpa using D.hasFDerivAt.fst.hasDerivAt
private theorem d_snd {W:ℝ→UP} {v:UP} {u:ℝ} (D:HasDerivAt W v u):HasDerivAt (fun t=>(W t).2) v.2 u:=by simpa using D.hasFDerivAt.snd.hasDerivAt
def uvDet (a b:UP):ℂ:=a.1*b.2-a.2*b.1
theorem wronskian_d {ω:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolves ω B W) (K:uvSolves ω B Z)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):HasDerivAt (fun t=>uvDet (W t) (Z t)) 0 u:=by
  have a:=H u h;have b:=K u h
  apply (((d_fst a).mul (d_snd b)).sub ((d_snd a).mul (d_fst b))).congr_deriv
  unfold uvVector;ring
theorem wronskian_const {ω:ℝ} {B:Band} {W Z:ℝ→UP} (H:uvSolves ω B W) (K:uvSolves ω B Z)
    (CW:∀u:ℝ,0<u→ContinuousAt W u) (CZ:∀u:ℝ,0<u→ContinuousAt Z u)
    {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):uvDet (W x) (Z x)=uvDet (W 1) (Z 1):=by
  have C:ContinuousOn (fun t=>uvDet (W t) (Z t)) (Icc x 1):=by
    intro t ht;have a:=CW t (hx.1.trans_le ht.1);have b:=CZ t (hx.1.trans_le ht.1)
    exact ((a.fst.mul b.snd).sub (a.snd.mul b.fst)).continuousWithinAt
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 C
       (fun t ht=>wronskian_d H K ⟨hx.1.trans ht.1,ht.2⟩) (intervalIntegrable_const (c:=(0:ℂ)))
  have q:uvDet (W 1) (Z 1)-uvDet (W x) (Z x)=0:=by simpa using E.symm
  exact (sub_eq_zero.mp q).symm
set_option maxHeartbeats 350000 in
theorem uv_basis_det {ω:ℝ} {B:Band} {S N:X} (A:Law 4 (uvData ω B 1 0) S) (D:Law 4 (uvData ω B 0 1) N):
    uvDet (uvPair ω B 1 S 1) (uvPair ω B 0 N 1)=4:=by
  have P:=uTensor_limit ω B 1 S
  have Q:=normalCanon_limit D;simp only [mul_one] at Q
  have R:=normal4_limit D
  have J:=uCanon2_limit A
  have V: Tendsto (fun t=>uTensor ω B 0 N t*uCanon ω B 1 S t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have e:=(((us_limit B).pow 2).mul R).mul J
    simp only [zero_pow (by decide:2≠0),zero_mul] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
    field_simp [ofReal_ne_zero.mpr (us_pos B h).ne'] <;>ring
  have F: Tendsto (fun t=>uvDet (uvPair ω B 1 S t) (uvPair ω B 0 N t)) (𝓝[>] (0:ℝ)) (𝓝 4):=by
    unfold uvDet uvPair
    simpa only [one_mul,sub_zero,mul_comm] using (P.mul Q).sub V
  have E:∀ᶠ t:ℝ in 𝓝[>] 0,uvDet (uvPair ω B 1 S t) (uvPair ω B 0 N t)=uvDet (uvPair ω B 1 S 1) (uvPair ω B 0 N 1):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t ht h1
    exact wronskian_const (uvPair_d A) (uvPair_d D) (fun _=>uvPair_contAt ω B 1 S) (fun _=>uvPair_contAt ω B 0 N) ⟨ht,h1.le⟩
  exact tendsto_nhds_unique tendsto_const_nhds (F.congr' E)
theorem cramer_uv (A B W:UP) (h:uvDet A B=4):
    W=(uvDet W B/4)•A+(uvDet A W/4)•B:=by
  have nh:uvDet A B≠0:=by rw [h];norm_num
  rw [←h];ext1
  · change W.1=uvDet W B/uvDet A B*A.1+uvDet A W/uvDet A B*B.1
    field_simp [nh];unfold uvDet;ring
  · change W.2=uvDet W B/uvDet A B*A.2+uvDet A W/uvDet A B*B.2
    field_simp [nh];unfold uvDet;ring
def pairFlux (W:UP):ℝ:=(conj W.1*W.2).im
theorem pairFlux_d {ω:ℝ} {B:Band} {W:ℝ→UP} (H:uvSolves ω B W)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>pairFlux (W t)) 0 u:=by
  have D:=H u h
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (d_fst D)
  apply (imCLM.hasFDerivAt.comp_hasDerivAt u (C.mul (d_snd D))).congr_deriv
  unfold uvVector
  simp [Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.div_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_succ] <;>ring
theorem pairFlux_const {ω:ℝ} {B:Band} {W:ℝ→UP} (H:uvSolves ω B W)
    (CW:∀u:ℝ,0<u→ContinuousAt W u) {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):
    pairFlux (W x)=pairFlux (W 1):=by
  have C:ContinuousOn (fun t=>pairFlux (W t)) (Icc x 1):=by
    intro t ht;have a:=CW t (hx.1.trans_le ht.1)
    exact (continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp a.fst).mul a.snd)).continuousWithinAt
  have E:=constant_of_has_deriv_right_zero (a:=x) (b:=1) (f:=fun t=>pairFlux (W t)) C
    (fun y hy=>(pairFlux_d H ⟨hx.1.trans_le hy.1,hy.2⟩).hasDerivWithinAt)
  exact (E 1 ⟨hx.2,le_rfl⟩).symm
#print axioms uv_basis_det
#print axioms pairFlux_const
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

