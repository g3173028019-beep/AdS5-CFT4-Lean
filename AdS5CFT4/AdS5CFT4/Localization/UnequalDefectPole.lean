import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The actual folded simple pole in the unequal Wilson-defect correlator
Source: Barrat--Gimenez-Grau--Liendo 2205.09765, (3.10--11), (5.18--21).
The original collinear bulk BPS pole and use of the dispersion relation are
physical inputs. The residue below is the actual limit of the full rational
singular kernel after multiplication by its pole coordinate. -/
noncomputable section
open Filter Complex
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect

def den (r w:ℂ):ℂ := (1-r*w)*(1-r/w)

def poleShape (r σ:ℂ):ℂ :=
  2*r^2/((1+r)^3*(1-r))*(2*σ-(1+4*r+r^2)/(3*(1+r)^2)*σ^2)

def foldKernel (w u:ℂ):ℂ := w*(1-u^2)/(u*(u-w)*(1-w*u))
/-- The literal collinear pole in the moving square-root variable.  Along
the positive real chart v=√(ru), v→r at u→r. Here v is kept explicit to
avoid choosing a global complex square-root branch. -/
def singular (r u v σ:ℂ):ℂ := poleShape v σ/(1-r/u)

def actualPole (r w σ:ℂ):ℂ :=
  -(3/4)*foldKernel w r*r*poleShape r σ

lemma removePole {r u w v σ:ℂ} (U:u≠0)(UR:u≠r)
    (UW:u≠w)(W:1-w*u≠0):
    (u-r)*(foldKernel w u*singular r u v σ)=
      w*(1-u^2)/((u-w)*(1-w*u))*poleShape v σ := by
  have E:1-r/u≠0:=by intro H;apply UR;field_simp [U] at H;linear_combination H
  unfold foldKernel singular
  have D:u-w≠0:=sub_ne_zero.mpr UW
  have E':u-r≠0:=sub_ne_zero.mpr UR
  rw [show 1-r/u=(u-r)/u by field_simp]
  field_simp [U,D,W,E']
  <;> ring

theorem residue {r w σ:ℂ} (R:r≠0)(RW:r≠w)(W:1-w*r≠0)
    (RP:1+r≠0)(RM:1-r≠0)
    (v:ℂ→ℂ)(V:Tendsto v (𝓝[≠] r) (𝓝 r)):
    Tendsto (fun u ↦ -(3/4)*((u-r)*(foldKernel w u*singular r u (v u) σ)))
      (𝓝[≠] r) (𝓝 (actualPole r w σ)) := by
  have I:Tendsto (fun u:ℂ ↦ u) (𝓝[≠] r) (𝓝 r):=nhdsWithin_le_nhds
  -- State the rational factor explicitly to keep denominator elaboration local.
  have ID:ContinuousAt (fun u:ℂ ↦ u) r:=continuous_id.continuousAt
  have C (z:ℂ):ContinuousAt (fun _:ℂ ↦ z) r:=continuous_const.continuousAt
  have S:ContinuousAt (fun u:ℂ ↦ 1+u) r:=(C 1).add ID
  have T:ContinuousAt (fun u:ℂ ↦ 1-u) r:=(C 1).sub ID
  have A₀:ContinuousAt (fun u:ℂ ↦ 2*u^2/((1+u)^3*(1-u))) r :=
    ((C 2).mul (ID.pow 2)).div ((S.pow 3).mul T) (mul_ne_zero (pow_ne_zero _ RP) RM)
  have A₁:ContinuousAt (fun u:ℂ ↦ (1+4*u+u^2)/(3*(1+u)^2)) r :=
    (((C 1).add ((C 4).mul ID)).add (ID.pow 2)).div ((C 3).mul (S.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ RP))
  have PC:ContinuousAt (fun u:ℂ ↦ poleShape u σ) r :=
    A₀.mul ((C (2*σ)).sub (A₁.mul (C (σ^2))))
  have P:Tendsto (fun u ↦ poleShape (v u) σ) (𝓝[≠] r) (𝓝 (poleShape r σ)) :=
    PC.tendsto.comp V
  have QC:ContinuousAt (fun u:ℂ ↦ w*(1-u^2)/((u-w)*(1-w*u))) r :=
    ((C w).mul ((C 1).sub (ID.pow 2))).div ((ID.sub (C w)).mul ((C 1).sub ((C w).mul ID)))
      (mul_ne_zero (sub_ne_zero.mpr RW) W)
  have Q:Tendsto (fun u:ℂ ↦ w*(1-u^2)/((u-w)*(1-w*u))) (𝓝[≠] r)
      (𝓝 (w*(1-r^2)/((r-w)*(1-w*r)))) := QC.tendsto.comp I
  have A:-(3/4)*((w*(1-r^2)/((r-w)*(1-w*r)))*poleShape r σ)=actualPole r w σ:=by
    unfold actualPole foldKernel
    have D:r-w≠0:=sub_ne_zero.mpr RW
    field_simp [R,D,W] <;> ring
  rw [←A]
  apply ((Q.mul P).const_mul (-(3/4):ℂ)).congr'
  have E₀:∀ᶠ u in 𝓝[≠] r, u≠0 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds R)
  have E₁:∀ᶠ u in 𝓝[≠] r, u≠w :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds RW)
  have E₂:∀ᶠ u:ℂ in 𝓝[≠] r, 1-w*u≠0:=by
    apply mem_nhdsWithin_of_mem_nhds
    apply IsOpen.mem_nhds _ W
    exact (isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const)
  filter_upwards [E₀,E₁,E₂,self_mem_nhdsWithin] with u h0 h1 h2 h3
  change -(3/4:ℂ)*(w*(1-u^2)/((u-w)*(1-w*u))*poleShape (v u) σ) = -(3/4)*((u-r)*(foldKernel w u*singular r u (v u) σ))
  rw [removePole h0 h3 h1 h2]

theorem folded_channels {r w σ:ℂ} (R:r≠0)(RW:r≠w)(W:1-w*r≠0)
    (RP:1+r≠0)(RM:1-r≠0)(ww:w≠0) :
    actualPole r w σ =
      -r^2*(1+4*r+r^2)/(2*den r w*(1+r)^4)*σ^2+
      3*r^2/(den r w*(1+r)^2)*σ := by
  unfold actualPole foldKernel poleShape den
  have E:1-r/w≠0:=by intro H;apply RW;field_simp [ww] at H;linear_combination -H
  rw [show 1-r*w=1-w*r by ring]
  field_simp
  <;> ring

#print axioms residue
#print axioms folded_channels
end AdS5CFT4.Localization.UnequalDefect
