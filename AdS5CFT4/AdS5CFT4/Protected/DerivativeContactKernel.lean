import AdS5CFT4.Protected.ScalarPoissonEquation
import AdS5CFT4.Protected.FourPointD

/-! # Genuine two-derivative vertex with four boundary insertions
Use the inverse Poincaré metric on the z derivative and the four transverse
orthonormal directions. Their pair contraction equals d₁d₂ times the
unshifted product minus twice |x₁−x₂|² times two raised legs. The correction
is pointwise bounded by the unshifted positive diagram at separated points. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Derivative
open Real MeasureTheory Filter
open scoped Topology

theorem kpow {z:ℝ} (hz:0<z) (d:ℝ) (u x:E4) :
    Kraw d z u x = genK 1 d z (dist u x^2) := by
  rw [Kraw,genK,div_rpow hz.le (by positivity),rpow_neg (by positivity)];ring

theorem vertical {z:ℝ} (hz:0<z) (d:ℝ) (u x:E4) :
    deriv (fun w=>Kraw d w u x) z=Kraw d z u x*(d/z-2*d*z/(dist u x^2+z^2)) := by
  have e : (fun w=>Kraw d w u x) =ᶠ[𝓝 z] fun w=>genK 1 d w (dist u x^2) :=
    (lt_mem_nhds hz).mono (fun _ h=>kpow h d u x)
  rw [e.deriv_eq,(gen_height 1 hz (by positivity)).deriv,kpow hz]

theorem horizontal {z:ℝ} (hz:0<z) (d:ℝ) (u x:E4) (i:Fin 4) :
    deriv (fun t=>Kraw d z (u+step i t) x) 0=Kraw d z u x*(-2*d*(u i-x i)/(dist u x^2+z^2)) := by
  let Q := dist u x^2+z^2
  let a := u i-x i
  have hQ : 0<Q := by dsimp [Q];positivity
  have E (t:ℝ) : Kraw d z (u+step i t) x=z^d*(Q+2*a*t+t^2)^(-d) := by
    rw [kpow hz,genK,one_mul,step_dist];unfold Q a;congr 2;ring
  have H := (((((hasDerivAt_id (0:ℝ)).const_mul (2*a)).const_add Q).add (hasDerivAt_pow 2 0)).rpow_const
    (p:=-d) (Or.inl (by simpa using hQ.ne'))).const_mul (z^d)
  simp_rw [E]
  rw [show deriv (fun t=>z^d*(Q+2*a*t+t^2)^(-d)) 0=_ from H.deriv,kpow hz,genK]
  simp only [Pi.add_apply,id_eq,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0),one_mul,mul_one, Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  rw [rpow_sub_one hQ.ne' (-d)]
  unfold a Q;ring

def dot (d e z:ℝ) (u x y:E4) := z^2*
  (deriv (fun t=>Kraw d t u x) z*deriv (fun t=>Kraw e t u y) z+
  ∑ i:Fin 4,deriv (fun t=>Kraw d z (u+step i t) x) 0*deriv (fun t=>Kraw e z (u+step i t) y) 0)

lemma polarization (u x y:E4) :
   (∑ i:Fin 4,(u i-x i)*(u i-y i))=
   (dist u x^2+dist u y^2-dist x y^2)/2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem dot_identity {z:ℝ} (hz:0<z) (d e:ℝ) (u x y:E4) :
    dot d e z u x y=d*e*(Kraw d z u x*Kraw e z u y-
      2*dist x y^2*Kraw (d+1) z u x*Kraw (e+1) z u y) := by
  have A : 0<dist u x^2+z^2:=by positivity
  have B : 0<dist u y^2+z^2:=by positivity
  have raised (δ:ℝ) (a:E4) : Kraw (δ+1) z u a=Kraw δ z u a*(z/(dist u a^2+z^2)) := by
    rw [Kraw,Kraw,rpow_add_one (by positivity : z/(dist u a^2+z^2)≠0)]
  have each (i:Fin 4) : deriv (fun t=>Kraw d z (u+step i t) x) 0*deriv (fun t=>Kraw e z (u+step i t) y) 0
      = (4*d*e*Kraw d z u x*Kraw e z u y/((dist u x^2+z^2)*(dist u y^2+z^2)))*((u i-x i)*(u i-y i)) := by
    rw [horizontal hz,horizontal hz];field_simp [A.ne',B.ne'];ring
  unfold dot;simp_rw [each]
  rw [←Finset.mul_sum,polarization,vertical hz,vertical hz,raised,raised]
  field_simp [hz.ne',A.ne',B.ne'];ring

theorem pair_bound {z:ℝ} (hz:0<z) (u x y:E4) :
    dist x y^2*(z/(dist u x^2+z^2))*(z/(dist u y^2+z^2)) ≤ 1 := by
  have H:dist x y ≤ dist u x+dist u y:=by simpa [dist_comm x u] using dist_triangle x u y
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg H 2) (sq_nonneg z)
  field_simp [show 0<dist u x^2+z^2 by positivity,show 0<dist u y^2+z^2 by positivity]
  nlinarith only [h,sq_nonneg (z^2-dist u x*dist u y)]

end AdS5CFT4.Protected.Witten.Contact.Four.Derivative
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Derivative.dot_identity
