import AdS5CFT4.SUSY.BoxCrossRoots
import AdS5CFT4.SUSY.BoxEulerContinuation

/-! # External-leg transformations of the actual one-loop box
Both transformations hold pointwise throughout the full non-collinear
real Euclidean chamber, and are derived from the same Feynman integral. -/
open Real Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.SeedGraphs
open BoxPoly IntegratedFrame Localization.BoxAngular Localization.BoxParameter BoxPeriod

theorem box_swap {u v:ℝ}(d:0<disc u v) : UDbox u v=UDbox v u := by
  obtain ⟨z,n,V,U⟩:=complex_chamber d
  have w:(1-z).im≠0:=by simpa using n
  have zc:z-conj z≠0:=by
    intro e;have E:=congrArg Complex.im e;simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at E
    exact n (by linarith)
  have A:=box_on_roots n;have B:=box_on_roots w
  have R:=global_box_reflection n
  rw [U,V,R] at A
  rw [sub_sub_cancel,V,U] at B
  have P:1-z-conj (1-z)= -(z-conj z):=by simp
  rw [P] at B
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ zc
  linear_combination A + B

theorem kelvin_all {r θ:ℝ}(p:0<r)(a:0<θ)(b:θ<π):
    smallBox r⁻¹ θ=r^2*smallBox r θ := by
  rcases le_total 1 r with g|l
  · have T:=kelvin a b g;field_simp [p.ne'] at T;simpa only [one_div,mul_comm] using T.symm
  · have I:=kelvin a b ((one_le_inv₀ p).mpr l)
    simpa only [inv_inv,inv_pow] using I

theorem box_invert {u v:ℝ}(d:0<disc u v):UDbox (u/v) v⁻¹=v*UDbox u v := by
  have V:0<v:=by unfold disc at d;nlinarith only [d,sq_nonneg (1+v-u)]
  let r:=sqrt v
  have P:0<r:=sqrt_pos.mpr V
  have S:r^2=v:=sq_sqrt V.le
  have D':0<(u-(1-r)^2)*((1+r)^2-u) := by rw [←disc_domain,S];exact d
  have H:u∈chamber r:=by
    rcases mul_pos_iff.mp D' with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨sub_pos.mp a,sub_pos.mp b⟩
    · exfalso;nlinarith only [a,b,P]
  rw [←frame_image P] at H
  obtain ⟨θ,hθ,e⟩:=H
  rw [←e,←S,←inv_d θ P.ne',←inv_pow,bchart,bchart,kelvin_all P hθ.1 hθ.2]

#print axioms box_swap
#print axioms box_invert
end AdS5CFT4.SUSY.SeedGraphs
