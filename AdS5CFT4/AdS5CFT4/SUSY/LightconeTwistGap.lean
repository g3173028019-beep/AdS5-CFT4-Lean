import AdS5CFT4.SUSY.LightconeCrossingLimit
/-! Positive actual lightcone comparison. If the scaled boundary of a
remaining (possibly infinitely many cells) tail equals the crossed
identity boundary, its left exponent cannot be bounded strictly above
the identical external dimension. The argument only compares interior
convergent positive sums before taking the physical lightcone limits. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def scaledTail{ι:Type*}(d:ι→Mode)(Δ x y:ℝ):ℝ:=(1-y)^Δ*lcSum d x y

lemma actual_left_ratio{ι:Type*}(d:ι→Mode)(x b y:ℝ)(X:x∈UnitOpen)(B:b∈UnitOpen)(i:ι):
    lcCell d x y i=(rho x/rho b)^(d i).left*lcCell d b y i:=by
  have R:0<rho b:=radial_pos B.1 B.2
  have P:0≤rho x/rho b:=div_nonneg (radial_pos X.1 X.2).le R.le
  have E:rho x=(rho x/rho b)*rho b:=by field_simp [R.ne']
  unfold lcCell
  conv_lhs=> rw [E,mul_rpow P R.le]
  ring

lemma actual_left_comparison{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)
    (κ:ℝ)(K:∀i,(d i).weight≠0→κ≤(d i).left)
    (x b y:ℝ)(X:x∈UnitOpen)(B:b∈UnitOpen)(Y:y∈UnitOpen)(XB:x≤b):
    lcSum d x y≤(rho x/rho b)^κ*lcSum d b y:=by
  have R:0<rho x/rho b:=div_pos (radial_pos X.1 X.2) (radial_pos B.1 B.2)
  have Q:rho x/rho b≤1:=(div_le_one (radial_pos B.1 B.2)).mpr (radial_mono X B XB)
  unfold lcSum
  rw [←tsum_mul_left]
  apply (S x X y Y).tsum_le_tsum _ ((S b B y Y).mul_left _)
  intro i
  by_cases Z:(d i).weight=0
  · simp [lcCell,Z]
  rw [actual_left_ratio d x b y X B]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge R Q (K i Z)) (lcCell_nonneg d P b y B Y i)

theorem actual_left_limit_comparison{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)
    (Δ κ:ℝ)(K:∀i,(d i).weight≠0→κ≤(d i).left)
    (L:∀x∈UnitOpen,Tendsto (scaledTail d Δ x) (𝓝[<] (1:ℝ)) (𝓝 (lightconeLimit Δ x)))
    (x b:ℝ)(X:x∈UnitOpen)(B:b∈UnitOpen)(XB:x≤b):
    lightconeLimit Δ x≤(rho x/rho b)^κ*lightconeLimit Δ b:=by
  have V:∀ᶠ y in 𝓝[<] (1:ℝ),scaledTail d Δ x y≤(rho x/rho b)^κ*scaledTail d Δ b y:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    have Y:y∈UnitOpen:=hy
    have R:0≤(1-y)^Δ:=Real.rpow_nonneg (by linarith [Y.2]) _
    have E:=mul_le_mul_of_nonneg_left (actual_left_comparison d P S κ K x b y X B Y XB) R
    simpa [scaledTail,mul_left_comm] using E
  exact le_of_tendsto_of_tendsto (L x X) ((L b B).const_mul _) V

lemma scalar_left_gap_impossible(Δ κ:ℝ)(A:0<Δ)(B:Δ<κ)
    (L:∀x∈Ioo (0:ℝ) (1/2),lightconeLimit Δ x≤(rho x/rho (1/2))^κ):False:=by
  have R:0<rho (1/2):=radial_pos (by norm_num) (by norm_num)
  have K:0<κ:=A.trans B
  have V:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),1≤x^(κ-Δ)/(rho (1/2))^κ:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with x hx
    have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
    have D:0<1-x:=by linarith [X.2]
    have E:x≤x/(1-x):=by
      apply (le_div_iff₀ D).mpr
      nlinarith [sq_nonneg x]
    have F:x^Δ≤lightconeLimit Δ x:=rpow_le_rpow hx.1.le E A.le
    have U:(rho x/rho (1/2))^κ≤(x/rho (1/2))^κ:=
      rpow_le_rpow (div_nonneg (radial_pos X.1 X.2).le R.le)
        (div_le_div_of_nonneg_right (radial_le_source X) R.le) K.le
    have J:=F.trans ((L x hx).trans U)
    rw [div_rpow hx.1.le R.le] at J
    have Z:0<x^Δ:=rpow_pos_of_pos hx.1 _
    have Y:0<(rho (1/2))^κ:=rpow_pos_of_pos R _
    rw [←div_le_div_iff_of_pos_right Z] at J
    rw [div_self Z.ne',div_div] at J
    rw [rpow_sub hx.1]
    have T:(x^κ/x^Δ)/(rho (1/2))^κ=x^κ/((rho (1/2))^κ*x^Δ):=by
      field_simp [Z.ne',Y.ne']
    rw [T]
    exact J
  have T:Tendsto (fun x:ℝ=>x^(κ-Δ)/(rho (1/2))^κ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Z:Tendsto (fun x:ℝ=>x^(κ-Δ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [zero_rpow (sub_ne_zero.mpr B.ne')] using
        (continuous_rpow_const (sub_nonneg.mpr B.le)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    simpa using Z.div_const ((rho (1/2))^κ)
  have E:1≤(0:ℝ):=le_of_tendsto_of_tendsto tendsto_const_nhds T V
  linarith

theorem actual_lightcone_tail_low_exponent{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)
    (Δ κ:ℝ)(A:0<Δ)(B:Δ<κ)
    (L:∀x∈UnitOpen,Tendsto (scaledTail d Δ x) (𝓝[<] (1:ℝ)) (𝓝 (lightconeLimit Δ x))):
    ∃i,(d i).weight≠0 ∧ (d i).left<κ:=by
  by_contra! N
  apply scalar_left_gap_impossible Δ κ A B
  intro x hx
  have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
  have C:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have E:=actual_left_limit_comparison d P S Δ κ N L x (1/2) X C hx.2.le
  have L0:lightconeLimit Δ (1/2)=1:=by
    unfold lightconeLimit
    rw [show (1/2:ℝ)/(1-1/2)=1 by norm_num,Real.one_rpow]
  rw [L0,mul_one] at E
  exact E

#print axioms actual_left_comparison
#print axioms actual_lightcone_tail_low_exponent
end AdS5CFT4.SUSY.PositiveLightcone
