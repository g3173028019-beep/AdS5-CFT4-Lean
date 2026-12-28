import AdS5CFT4.Perturbative.CuspNormalMetric

/-! # Actual second variation and the physical bosonic masses of the null cusp

A common scalar parameter deforms all eight arbitrary local normal fields.
We extract the quadratic coefficient as an ordinary two-sided Peano limit of
the exact Nambu–Goto Gram area, not by diagonalizing a guessed mass list.
To report positive Euclidean determinants only the single timelike target
normal is Wick rotated; its real-area Hessian has explicitly negative sign. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Filter CircularString Set
open scoped Topology
set_option linter.unusedSimpArgs false

theorem area_hessian (s y : ℝ) (d : Data) (a b : Dir)
    (as' : a.s=1) (ay : a.y=0) (bs : b.s=0) (by' : b.y=1) :
    Tendsto (fun t : ℝ=>2*(sqrt (detG s y t d a b)-1/2)/t^2) (𝓝[≠] 0)
       (𝓝 (mass d+kin a a+kin b b)) :=by
  let R :=remainder d a b
  have H : Tendsto R (𝓝 (0:ℝ)) (𝓝 ((mass d+kin a a+kin b b)/2)) :=by
    simpa only [remainder_zero] using (remainder_cont d a b).tendsto
  have P : Tendsto (fun x : ℝ=>1+x^2*(dot d.h d.h-d.f^2)) (𝓝 0) (𝓝 1) :=by
    have c : Continuous (fun x : ℝ=>1+x^2*(dot d.h d.h-d.f^2)):=by fun_prop
    simpa using c.tendsto 0
  have G : Tendsto (fun t : ℝ=>1/4+t^2*R t) (𝓝 0) (𝓝 (1/4)) :=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)/4)).add (((show Tendsto (fun x : ℝ=>x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).mul H)
  have D : Tendsto (fun t=>detG s y t d a b) (𝓝 (0:ℝ)) (𝓝 (1/4)) :=by
    apply G.congr';filter_upwards [P.eventually_const_lt zero_lt_one] with t ht
    exact (det_exact s y t d a b as' ay bs by' ht.le).symm
  have F:=Real.continuous_sqrt.continuousAt.tendsto.comp D
  have W := (H.const_mul 2).div (F.add_const (1/2:ℝ)) (by norm_num)
  have val : 2*((mass d+kin a a+kin b b)/2)/(sqrt (1/4)+1/2)=mass d+kin a a+kin b b:=by norm_num;ring
  rw [val] at W
  have hp:= (P.eventually_const_lt zero_lt_one).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hd:= (D.eventually_const_lt (by norm_num : (0:ℝ)<1/4)).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply (W.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr'
  filter_upwards [hp,hd,self_mem_nhdsWithin] with t ht dt ne
  have n : t≠0:=ne
  have den : sqrt (detG s y t d a b)+1/2≠0:=by positivity
  have E:=det_exact s y t d a b as' ay bs by' ht.le
  have T:=Real.sq_sqrt dt.le
  dsimp only [R,Function.comp_apply,Pi.div_apply]
  field_simp [den,n]
  linear_combination (norm:=ring) -4*T-4*E

def axis (d : Data) (i : Bool) : Dir :=
  ⟨if i then 1 else 0,if i then 0 else 1,rad*d.f,scale rad d.h,scale rad d.w⟩
def positiveKin (a : Data) :=a.f^2+dot a.h a.h+dot a.w a.w
def positiveMass (d : Data) :=4*d.f^2+2*dot d.h d.h

/-- Real quadratic density in proper orthonormal worldsheet coordinates.
The right hand side exhibits all eight modes and no mixed second derivative.
Here a,b are the two independent proper-coordinate first jets. -/
theorem orthonormal_real (d a b : Data) :
    2*(mass d+kin (axis a true) (axis a true)+kin (axis b false) (axis b false)) =
      positiveKin a+positiveKin b+positiveMass d-2*(a.f^2+b.f^2+4*d.f^2) :=by
  simp only [mass,kin,axis,dot_scale,positiveKin,positiveMass]
  linear_combination (norm:=ring) (2*(-a.f^2+dot a.h a.h+dot a.w a.w-b.f^2+dot b.h b.h+dot b.w b.w))*rad_sq

theorem eight_normals (d a b : Data) (s y : ℝ) :
    Tendsto (fun t : ℝ=>2*(2*sqrt (detG s y t d (axis a true) (axis b false))-1)/t^2)
      (𝓝[≠] 0) (𝓝 (positiveKin a+positiveKin b+positiveMass d-2*(a.f^2+b.f^2+4*d.f^2))) :=by
  have H:=(area_hessian s y d (axis a true) (axis b false) rfl rfl rfl rfl).const_mul 2
  rw [orthonormal_real] at H
  apply H.congr;intro t;ring

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.eight_normals
