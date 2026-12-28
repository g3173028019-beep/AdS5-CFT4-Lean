import AdS5CFT4.Protected.SplitHarmonicHyperboloid
import AdS5CFT4.Protected.SplitHarmonicGreenBoundary

/-! Physical radial Laplace–Beltrami readout on the actual H⁵
geodesic frame, plus its independently normalized scalar split
Green difference. Only the selected scalar harmonic geometry
is established, not a full Plancherel resolution. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Matrix Set Filter
open scoped Topology
def geometricFlux(ν u:ℝ)(n:Vec5)(e:Fin 4→Vec5):ℂ:=
  (Real.sqrt (frameMetric u n e).det:ℝ)*deriv (zonal ν) u
theorem actual_radial_LB(ν u:ℝ)(hu:0<u)(n:Vec5)(e:Fin 4→Vec5)
    (hn:dot5 n n=1)(h0:∀i,dot5 n (e i)=0)(he:∀i j,dot5 (e i) (e j)=if i=j then 1 else 0):
    deriv (fun x=>geometricFlux ν x n e) u/(Real.sqrt (frameMetric u n e).det:ℂ)=
      -(4+(ν:ℂ)^2)*zonal ν u:=by
  have E:(fun x=>geometricFlux ν x n e)=fun x=>(Real.sinh x:ℂ)^4*((3/4:ℂ)*mean1 ν x):=by
    ext x
    rw [geometricFlux,actual_radial_density x n e hn h0 he,(zonal_jet ν x).deriv]
    push_cast;rfl
  rw [E,actual_radial_density u n e hn h0 he]
  have H:=((Real.hasDerivAt_sinh u).ofReal_comp.pow 4).mul ((mean_second ν u).const_mul (3/4:ℂ))
  have J:=H.deriv
  change deriv (fun x:ℝ=>(Real.sinh x:ℂ)^4*((3/4:ℂ)*mean1 ν x)) u=_ at J
  rw [J]
  have H:=actual_mean_harmonic ν u hu
  rw [principal_mass] at H
  have S:(Real.sinh u:ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
  simp only [Nat.cast_ofNat,show (4:ℕ)-1=3 from rfl,Pi.pow_apply,Complex.ofReal_pow]
  change ((4:ℂ)*(Real.sinh u:ℂ)^3*(Real.cosh u:ℂ)*((3/4:ℂ)*mean1 ν u)+
      (Real.sinh u:ℂ)^4*((3/4:ℂ)*mean2 ν u))/(Real.sinh u:ℂ)^4=
    -(4+(ν:ℂ)^2)*((3/4:ℂ)*mean0 ν u)
  field_simp [S]
  field_simp [S] at H
  linear_combination H
#print axioms actual_radial_LB
end AdS5CFT4.Protected.SplitH
