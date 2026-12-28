import AdS5CFT4.Gauge.ShearComplexUVData
/-! Holomorphic complex-frequency UV/source-normalizable families at
a FIXED interior matching radius. The actual polynomial coefficient
functions were isolated over the real radial band. The checked general
Banach Euler-family theorem constructs a local holomorphic solution
family, not just different unrelated classical choices for each q. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (S)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped ContDiff Topology
def C0map (B:Band):S:=realMap (C0 B) (C0_cont B)
def C2map (B:Band):S:=realMap (C2 B) (C2_cont B)
def H2map (B:Band):S:=realMap (H2 B) (H2_cont B)
def H4map (B:Band):S:=realMap (H4 B) (H4_cont B)
def H6map (B:Band):S:=realMap (H6 B) (H6_cont B)
theorem coef_map_poly (q:ℂ) (B:Band):complexMap (uvCoefCC q B) (uvCoefCC_cont q B)=C0map B+q^2•C2map B:=by
  ext t;change uvCoefCC q B t=(C0 B t:ℂ)+q^2*(C2 B t:ℂ)
  exact uvCoefCC_poly q B t
theorem tip_map_poly (q:ℂ) (B:Band):complexMap (uvHC q B) (uvHC_cont q B)=
    (-(B.a:ℂ)^2)•(q^2•H2map B+q^4•H4map B+q^6•H6map B):=by
  ext t;change uvHC q B t=-(B.a:ℂ)^2*(q^2*(H2 B t:ℂ)+q^4*(H4 B t:ℂ)+q^6*(H6 B t:ℂ))
  exact uvHC_poly q B t
theorem coef_holo (B:Band) (z:ℂ):
    ContDiffAt ℂ ω (fun q=>complexMap (uvCoefCC q B) (uvCoefCC_cont q B)) z:=by
  simp_rw [coef_map_poly]
  exact contDiffAt_const.add ((contDiffAt_id.pow 2).smul contDiffAt_const)
theorem tip_holo (B:Band) (z:ℂ):
    ContDiffAt ℂ ω (fun q=>complexMap (uvHC q B) (uvHC_cont q B)) z:=by
  simp_rw [tip_map_poly]
  have A:ContDiffAt ℂ ω (fun q:ℂ=>q^2•H2map B) z:=(contDiffAt_id.pow 2).smul contDiffAt_const
  have C:ContDiffAt ℂ ω (fun q:ℂ=>q^4•H4map B) z:=(contDiffAt_id.pow 4).smul contDiffAt_const
  have D:ContDiffAt ℂ ω (fun q:ℂ=>q^6•H6map B) z:=(contDiffAt_id.pow 6).smul contDiffAt_const
  exact ((A.add C).add D).const_smul _
theorem uv_data_holo (B:Band) (src vev z:ℂ):OK (fun q=>uvDataC q B src vev) z:=by
  refine ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const,coef_holo B z,contDiffAt_const,contDiffAt_const,contDiffAt_const,?_⟩
  exact (tip_holo B z).const_smul src
theorem uv_holomorphic_family (B:Band) (src vev z:ℂ):
    ∃σ:ℝ,ContDiffAt ℂ ω (fun q=>sol 4 σ (uvDataC q B src vev)) z ∧
      ∀ᶠ q in 𝓝 z,Law 4 (uvDataC q B src vev) (sol 4 σ (uvDataC q B src vev)):=by
  exact family 4 (fun q=>uvDataC q B src vev) z (uv_data_holo B src vev z) (by norm_num [uvDataC])
#print axioms uv_holomorphic_family
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

