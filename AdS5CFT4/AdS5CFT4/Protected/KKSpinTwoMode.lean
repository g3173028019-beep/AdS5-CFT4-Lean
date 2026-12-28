import AdS5CFT4.Protected.KKSpinTwoRicci
import AdS5CFT4.Protected.KKSpinTwoAngular
/-! Opposite transverse metric perturbations in ten-dimensional AdS5×S5.
The two fibre logarithms f± use f0=-log z and opposite H/2. The base
trace is −3/z in z and cos/sin factors in the round polar chart;
the two fibre volume contributions supply the remaining −2/z. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Real Finset
def differenceJets (G:I→I→ℝ)(Γ:I→I→I→ℝ)(f H:ℝ)(df dH dg dgradH:I→ℝ):Jets where
 base:=Γ
 ginv:=G
 f:=![f+H/2,f-H/2]
 df:=![fun i=>df i+dH i/2,fun i=>df i-dH i/2]
 dgrad:=![fun i=>dg i+dgradH i/2,fun i=>dg i-dgradH i/2]
theorem determinant_cancel(f H:ℝ):
 Real.exp (2*(f+H/2))*Real.exp (2*(f-H/2))=Real.exp (2*f)*Real.exp (2*f):=by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
theorem true_shear(G:I→I→ℝ)(Γ:I→I→I→ℝ)(f H:ℝ)(df dH dg dgradH:I→ℝ):
 let J:=differenceJets G Γ f H df dH dg dgradH
 fiberR J 0/J.g 0-fiberR J 1/J.g 1=
 -(∑i:I,(dgradH i+((∑j:I,Γ j j i)+2*df i)*(∑j:I,G i j*dH j))):=by
 dsimp only
 let J:=differenceJets G Γ f H df dH dg dgradH
 have E(a:F):fiberR J a/J.g a= -(∑i:I,(J.dgrad a i+ (∑j:I,J.base j j i)*J.B a i+(∑b:F,J.df b i)*J.B a i)):=by
  rw [fiber_exact]
  have nz:J.g a≠0:=(Real.exp_pos (2*J.f a)).ne'
  field_simp [nz] <;>ring
 change fiberR J 0/J.g 0-fiberR J 1/J.g 1=_
 let R(a:F)(i:I):ℝ:=J.dgrad a i+(∑j:I,J.base j j i)*J.B a i+(∑b:F,J.df b i)*J.B a i
 rw [E,E]
 change -(∑i,R 0 i)-(-(∑i,R 1 i))=_
 rw [show -(∑i,R 0 i)-(-(∑i,R 1 i))= -((∑i,R 0 i)-(∑i,R 1 i)) by ring,←sum_sub_distrib]
 apply congrArg Neg.neg
 apply sum_congr rfl;intro i _
 unfold R
 unfold J
 unfold Jets.B differenceJets
 simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons]
 have B:(∑j:I,G i j*(df j+dH j/2))-(∑j:I,G i j*(df j-dH j/2))=(∑j:I,G i j*dH j):=by
  rw [←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
 linear_combination (norm:=ring_nf) ((∑j:I,Γ j j i)+2*df i)*B
def wave(d k z θ φ:ℝ):ℝ:=z^d*Angular.radialMode k θ*Angular.phaseMode k φ
def radialBulk(d z:ℝ):ℝ:=z^2*deriv (deriv (fun t:ℝ=>t^d)) z-3*z*deriv (fun t=>t^d) z
theorem radial_mode(d:ℝ){z:ℝ}(hz:0<z):
 radialBulk d z=d*(d-4)*z^d:=by
 have F(t:ℝ)(ht:0<t):HasDerivAt (fun x:ℝ=>x^d) (d*t^(d-1)) t:=hasDerivAt_rpow_const (Or.inl ht.ne')
 have e:deriv (fun t:ℝ=>t^d)=ᶠ[nhds z] fun t=>d*t^(d-1):=by
  filter_upwards [lt_mem_nhds hz] with t ht using (F t ht).deriv
 have dd:=((hasDerivAt_rpow_const (x:=z) (p:=d-1) (Or.inl hz.ne')).const_mul d)
 unfold radialBulk;rw [e.deriv_eq,dd.deriv,(F z hz).deriv]
 have h₂:z^2*z^(d-1-1)=z^d:=by rw [←rpow_natCast,←rpow_add hz];congr 1;push_cast;ring
 have h₁:z*z^(d-1)=z^d:=by rw [mul_comm,←rpow_add_one hz.ne'];congr 1;ring
 calc _=(d*(d-1))*(z^2*z^(d-1-1))-3*d*(z*z^(d-1)):=by ring
      _=_:=by rw [h₂,h₁];ring
/-- Actual separated operator from the metric and isotropic RR stress:
the ten-dimensional trace difference requires the sum of the radial and
sphere Laplacians to vanish. This endpoint does not assume the KK mass. -/
def physicalOperator(d k z θ φ:ℝ):ℝ:=radialBulk d z*Angular.radialMode k θ*Angular.phaseMode k φ+
 z^d*Angular.actualSphereLap 3 k θ φ
theorem actual_family(d k z θ φ:ℝ)(hz:0<z)(hs:0<sin θ)(hc:0<cos θ):
 physicalOperator d k z θ φ=(d*(d-4)-k*(k+4))*wave d k z θ φ:=by
 rw [physicalOperator,radial_mode d hz,Angular.actual_laplacian 3 k θ φ hs hc];unfold wave;ring
theorem positive_dim {d k:ℝ}(hk:0≤k)(hd:1<d):d*(d-4)=k*(k+4) ↔ d=k+4:=by
 constructor
 · intro h
   have e:(d-k-4)*(d+k)=0:=by linear_combination h
   have v:0<d+k:=by linarith
   have a: d-k-4=0:=(mul_eq_zero.mp e).resolve_right v.ne'
   linarith
 · rintro rfl;ring
theorem physical_spin_two {d k:ℝ}(hk:0≤k)(hd:1<d):
 (∀z θ φ:ℝ,0<z→0<sin θ→0<cos θ→physicalOperator d k z θ φ=0) ↔ d=k+4:=by
 constructor
 · intro h
   have s:0<sin (π/4):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
   have c:0<cos (π/4):=cos_pos_of_mem_Ioo (by constructor<;>linarith [pi_pos])
   have H:=h 1 (π/4) 0 zero_lt_one s c
   rw [actual_family d k 1 _ _ zero_lt_one s c] at H
   have q:wave d k 1 (π/4) 0≠0:=by unfold wave Angular.radialMode Angular.phaseMode;rw [one_rpow,one_mul,mul_zero,cos_zero,mul_one];exact (rpow_pos_of_pos s _).ne'
   exact (positive_dim hk hd).mp (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right q))
 · intro h z θ φ hz hs hc
   rw [actual_family d k z θ φ hz hs hc,h];ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.true_shear
#print axioms AdS5CFT4.Protected.KK.Shear.physical_spin_two
