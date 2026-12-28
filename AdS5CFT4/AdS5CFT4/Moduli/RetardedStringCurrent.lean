import AdS5CFT4.Moduli.RetardedStringMetric
/-! Actual inverse metric and Nambu–Goto target-coordinate flux, before
the overall minus tension. Boundary components are written with the
constant boundary Minkowski index already raised. The fifth equation
contains the nonzero target derivative of the AdS warp factor. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Matrix Finset
open scoped BigOperators

def density(L:ℝ)(X:Trajectory)(s z:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  Real.sqrt (-(induced L X s z).det) • (induced L X s z)⁻¹
theorem density_actual {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    density L X s z=!![0,-1;-1,1-z^2*acc2 X s]:=by
  have hf:f L z≠0:=by unfold f;positivity
  rw [density,(lorentzian hL hz X s).2.2,Matrix.inv_def,(lorentzian hL hz X s).1,Ring.inverse_eq_inv,induced_matrix,Matrix.adjugate_fin_two_of]
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [Matrix.smul_apply] <;>field_simp <;>ring
def horizontal(L:ℝ)(X:Trajectory)(s z:ℝ)(i:Fin 2)(μ:Fin 4):ℝ:=
  f L z*∑j:Fin 2,density L X s z i j*plane X s z j μ
def vertical(L:ℝ)(X:Trajectory)(s z:ℝ)(i:Fin 2):ℝ:=
  f L z*∑j:Fin 2,density L X s z i j*depth j
theorem horizontal_rows {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(μ:Fin 4):
    horizontal L X s z 0 μ= -(f L z)*X.u s μ ∧
    horizontal L X s z 1 μ= -L^2*(X.a s μ/z+acc2 X s*X.u s μ):=by
  simp only [horizontal,density_actual hL hz,Fin.sum_univ_two,plane,timeTan]
  simp [f] <;> field_simp <;> ring
theorem vertical_rows {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    vertical L X s z 0= -(f L z) ∧ vertical L X s z 1=f L z-L^2*acc2 X s:=by
  simp [vertical,density_actual hL hz,Fin.sum_univ_two,depth,f] <;> field_simp <;> ring

theorem horizontal_equation {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(μ:Fin 4):
    deriv (fun t↦horizontal L X t z 0 μ) s+
        deriv (fun r↦horizontal L X s r 1 μ) z=0:=by
  have a:HasDerivAt (fun t↦horizontal L X t z 0 μ) (-(f L z)*X.a s μ) s:=by
    convert (X.du s μ).const_mul (-(f L z)) using 1;funext t;exact (horizontal_rows hL hz X t μ).1
  have one:HasDerivAt (fun r:ℝ↦X.a s μ/r) (-X.a s μ/z^2) z:=by
    convert (hasDerivAt_const z (X.a s μ)).div (hasDerivAt_id z) hz.ne' using 1
    · rfl
    · change -X.a s μ/z^2=(0*z-X.a s μ*1)/z^2;ring
  have b:HasDerivAt (fun r↦horizontal L X s r 1 μ)
      ((-L^2)*(-X.a s μ/z^2)) z:=by
    apply (one.add_const (acc2 X s*X.u s μ) |>.const_mul (-L^2)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with r hr;exact (horizontal_rows hL hr X s μ).2
  rw [a.deriv,b.deriv,f];ring

theorem warp_derivative (L:ℝ){z:ℝ}(hz:0<z):HasDerivAt (f L) (-2*f L z/z) z:=by
  unfold f;convert (hasDerivAt_const z (L^2)).div ((hasDerivAt_id z).pow 2) (pow_ne_zero 2 hz.ne') using 1
  · rfl
  · change -2*(L^2/z^2)/z=(0*z^2-L^2*((2:ℝ)*z^(2-1)*1))/(z^2)^2
    norm_num <;> field_simp <;> ring

def geometry_trace(L:ℝ)(X:Trajectory)(s z:ℝ):ℝ:=∑i:Fin 2,∑j:Fin 2,density L X s z i j*induced L X s z i j
theorem geometry_trace_actual {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    geometry_trace L X s z=2*f L z:=by
  simp [geometry_trace,density_actual hL hz,induced_matrix,Fin.sum_univ_two];ring
/-- Radial E-L source (1/2)√−g gᵃᵇ (∂_z G)∂ₐX∂ᵦX.
The full five-dimensional metric has ∂_z G=(f'/f)G. -/
def radialSource(L:ℝ)(X:Trajectory)(s z:ℝ):ℝ:=(deriv (f L) z/(2*f L z))*geometry_trace L X s z
theorem fifth_equation {L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    deriv (fun t↦vertical L X t z 0) s+deriv (fun r↦vertical L X s r 1) z=radialSource L X s z:=by
  have hf:f L z≠0:=by unfold f;positivity
  have a:(fun t↦vertical L X t z 0)=fun _↦-(f L z):=funext fun t↦(vertical_rows hL hz X t).1
  have b:HasDerivAt (fun r↦vertical L X s r 1) (-2*f L z/z) z:=by
    apply ((warp_derivative L hz).sub_const (L^2*acc2 X s)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with r hr;exact (vertical_rows hL hr X s).2
  rw [a,deriv_const,zero_add,b.deriv,radialSource,(warp_derivative L hz).deriv,geometry_trace_actual hL hz];field_simp
#print axioms horizontal_equation
#print axioms fifth_equation
end AdS5CFT4.Moduli.RetardedString
