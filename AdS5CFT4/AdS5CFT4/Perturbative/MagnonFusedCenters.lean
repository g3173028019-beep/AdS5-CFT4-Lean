import AdS5CFT4.Perturbative.MagnonIntertwinerSolution
/-! # True two-body total energy and central shortening at the algebraic pole.
Mixed Q/S use reciprocal braiding, so the actual diagonal sum of the
anticommutators gives the sum of the two fundamental energies on an
arbitrary amplitude. At c₂=U² c₁ the central characters have the exact
charge-two shortening, without presupposing a fused representation or
a physical pole on a selected analytic momentum sheet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
open Finset Complex
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
theorem mixed_braided (u v:ℂ) (L R K H:OddMap) (f:Tensor) (x y:Ix):
    braided u L R (braided v K H f) x y+braided v K H (braided u L R f) x y=
      bracket L K (fun z=>f z y) x+u*v*bracket R H (f x) y:=by
  have flip (i:Bool):sg (!i)= -sg i:=by cases i <;>simp [sg]
  have sq:sg x.1^2=1:=by rcases x with ⟨_|_,k⟩ <;>simp [sg]
  simp only [braided,bracket,eval,L.flip x,K.flip x,flip]
  linear_combination u*v*(R.coef y*H.coef (R.src y)*f x (H.src (R.src y))+
    H.coef y*R.coef (H.src y)*f x (R.src (H.src y)))*sq
theorem single_energy_actual (a b c d:ℂ) (f:Ix→ℂ) (x:Ix):
    (∑i:Bool,∑j:Bool,bracket (qmap a b i j) (smap c d j i) f x)/2=(a*d+b*c)*f x:=by
  rcases x with ⟨p,k⟩
  cases p <;>cases k <;>simp [Fintype.sum_bool,bracket,eval,qmap,smap,sg,δ] <;>ring
def totalEnergy (a b c d e f h k u:ℂ) (w:Tensor) (x y:Ix):ℂ:=
  (∑i:Bool,∑j:Bool,(braided u (qmap a b i j) (qmap e f i j)
      (braided u⁻¹ (smap c d j i) (smap h k j i) w) x y+
    braided u⁻¹ (smap c d j i) (smap h k j i)
      (braided u (qmap a b i j) (qmap e f i j) w) x y))/2
theorem true_total_energy (a b c d e f h k u:ℂ) (U:u≠0) (w:Tensor) (x y:Ix):
    totalEnergy a b c d e f h k u w x y=((a*d+b*c)+(e*k+f*h))*w x y:=by
  unfold totalEnergy
  simp_rw [mixed_braided u u⁻¹,mul_inv_cancel₀ U,one_mul,sum_add_distrib]
  rw [add_div,single_energy_actual,single_energy_actual];ring
namespace Intertwining
def totalP (g u v:ℂ):ℂ:=bpar g u+u^2*bpar g v
def totalK (g u v c1 c2:ℂ):ℂ:=c1*dpar g u c1+(u⁻¹)^2*c2*dpar g v c2
def totalC (g u v c1 c2:ℂ):ℂ:=(dpar g u c1+bpar g u*c1+dpar g v c2+bpar g v*c2)/2
theorem fused_shortening (g u v c1 c2:ℂ) (U:u≠0) (T0:T u c1 c2=0):
    totalC g u v c1 c2^2-totalP g u v*totalK g u v c1 c2=1:=by
  have H:c2=u^2*c1:=by unfold T at T0;linear_combination -T0
  subst c2
  unfold totalC totalP totalK dpar
  field_simp [U] <;>ring
theorem actual_fused_centers (g u v c1 c2:ℂ) (U:u≠0) (T0:T u c1 c2=0) (w:Tensor) (x y:Ix):
    let q:=fun i=>braided u (qmap 1 (bpar g u) i i) (qmap 1 (bpar g v) i i)
    let s:=fun i=>braided u⁻¹ (smap c1 (dpar g u c1) i i) (smap c2 (dpar g v c2) i i)
    q false (q true w) x y+q true (q false w) x y=totalP g u v*w x y ∧
    s false (s true w) x y+s true (s false w) x y=totalK g u v c1 c2*w x y ∧
    totalEnergy 1 (bpar g u) c1 (dpar g u c1) 1 (bpar g v) c2 (dpar g v c2) u w x y=
      2*totalC g u v c1 c2*w x y ∧
    totalC g u v c1 c2^2-totalP g u v*totalK g u v c1 c2=1:=by
  dsimp only
  obtain ⟨P,K⟩:=dynamic_centers 1 (bpar g u) c1 (dpar g u c1) 1 (bpar g v) c2 (dpar g v c2) u w x y
  refine ⟨?_,?_,?_,fused_shortening _ _ _ _ _ U T0⟩
  · simpa [totalP] using P
  · simpa [totalK,mul_assoc] using K
  · rw [true_total_energy _ _ _ _ _ _ _ _ _ U];unfold totalC;ring
end Intertwining
end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.true_total_energy
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_fused_centers
