import AdS5CFT4.Localization.SchurWilsonStrong
/-! Exact all-source center factor for the actual whole irreducible
character, including all its weight multiplicities. Also spell out
the fixed-rank strong slope in literal Young row lengths. -/
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SchurWilsonTableaux
open AnisotropicWilson

theorem exact_center_factor{N:ℕ}(H:0<N)(v:cartan N)(t:ℝ):
    sourceIntegral (scaled (traceFree v) t)=
      exp (-(t^2*(∑i,v i)^2)/(2*N))*sourceIntegral (scaled v t):=by
  have E:scaled (traceFree v) t=(fun i↦scaled v t i+ -(t*(∑j,v j)/N)):=by
    funext i;unfold scaled traceFree;ring
  rw [E,sourceIntegral_common_shift]
  congr 2
  have K:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  unfold scaled
  rw [←mul_sum]
  field_simp [K] <;> ring

theorem irrep_exact_center{c N:ℕ}(h:Fin c→ℕ)(H:0<N)(t:ℝ):
    irrepSU h N t=exp (-(t^2*(∑j:Fin c,(h j:ℝ))^2)/(2*N))*irrepU h N t:=by
  unfold irrepSU irrepU
  simp_rw [exact_center_factor H,total_weight,←mul_sum]
  ring

theorem irrep_actual_SU{c N:ℕ}(h:Fin c→ℕ)(H:0<N)(t:ℝ):
    irrepSU h N t=(∑f:Tableau h N,∫x:cartan N,weylWeight x*
      exp (t*∑i,weight f i*traceFree x i) ∂gaussianCartan N)/normFactor h N:=by
  unfold irrepSU
  simp_rw [source_center_actual H]

theorem literal_row_slope{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(K:0<N):
    Tendsto (fun lam:ℝ↦log (circleIrrepSU h N lam)/lam) atTop
      (𝓝 (((∑i:Fin N,((univ.filter (fun j:Fin c↦i.val<h j)).card:ℝ)^2)-
        (∑j:Fin c,(h j:ℝ))^2/N)/(8*N))):=by
  simpa only [lengthSq,highest_rows H] using fixed_rank_lambda H K

#print axioms irrep_exact_center
#print axioms literal_row_slope
end AdS5CFT4.Localization.SchurWilsonTableaux
