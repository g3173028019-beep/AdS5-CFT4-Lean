import AdS5CFT4.Localization.SurfacePrimaryIntegral
import AdS5CFT4.Localization.SurfaceWorldvolume
import AdS5CFT4.Localization.SurfaceGauge
/-! # Restore the all-maximal-charge one-point dictionary of a single probe D3.
The linearized D3 vertex coupling and harmonic normalization of
Drukker--Gomis--Matsuura (0805.4199, eqs. 3.36,3.42) are named physical
inputs. All four original real worldvolume coordinates are integrated,
with z the AdS₃ radial coordinate and azimuth phase restored.
-/
open Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SurfaceDictionary
def a (d u:ℝ):=d*sinh u/cosh u
def b (d u:ℝ):=d^2/(cosh u)^2
theorem bpos {d:ℝ}(D:0<d)(u:ℝ):0<b d u:=by unfold b;positivity
theorem acomp {d u:ℝ}(D:0<d)(U:0<u):0<a d u:=by unfold a;exact div_pos (mul_pos D (sinh_pos_iff.mpr U)) (cosh_pos _)
theorem sum (d u:ℝ):a d u^2+b d u=d^2:=by
  unfold a b
  field_simp [ne_of_gt (cosh_pos u)]
  linear_combination -(d^2)*cosh_sq_sub_sinh_sq u
theorem raw(n:ℕ){d u:ℝ}(D:0<d)(U:0<u):
    (∫p:ℂ × ℂ,SurfaceWorldvolume.vertex n (a d u) (b d u) p)=
    ((π^2*(a d u)^(n+2)/(((n:ℝ)+2)*((n:ℝ)+3)*d^2*(b d u)^(n+2)):ℝ):ℂ):=by
  rw [(SurfaceWorldvolume.Fubini n (acomp D U).le (bpos D u)).2,
    SurfacePrimaryIntegral.full n (acomp D U) (bpos D u),sum]
  push_cast
  field_simp [ne_of_gt D,ne_of_gt (bpos D u)] <;>ring
def bulk(n:ℕ)(d u θ:ℝ):ℂ:=
  ((((n:ℝ)+3)*sqrt ((n:ℝ)+2)*d^2/(π^2*(cosh u)^(n+2)):ℝ):ℂ)*
   Complex.exp ((θ:ℂ)*Complex.I)^(n+2)*
   (∫p:ℂ × ℂ,SurfaceWorldvolume.vertex n (a d u) (b d u) p)
theorem highest(n:ℕ){d u:ℝ}(D:0<d)(U:0<u)(θ:ℝ):
    bulk n d u θ=(((sinh u/d)^(n+2)/sqrt ((n:ℝ)+2):ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I)^(n+2):=by
  rw [bulk,raw n D U]
  have C:0<cosh u:=cosh_pos u
  have B:0<b d u:=bpos D u
  have J:0<(n:ℝ)+2:=by positivity
  have K: (sqrt ((n:ℝ)+2))^2=(n:ℝ)+2:=sq_sqrt J.le
  have Q: (a d u)/(b d u*cosh u)=sinh u/d:=by unfold a b;field_simp [D.ne',C.ne']
  have V:(((n:ℝ)+3)*sqrt ((n:ℝ)+2)*d^2/(π^2*(cosh u)^(n+2)))*
       (π^2*(a d u)^(n+2)/(((n:ℝ)+2)*((n:ℝ)+3)*d^2*(b d u)^(n+2)))=
     (a d u/(b d u*cosh u))^(n+2)/sqrt ((n:ℝ)+2):=by
    rw [div_pow,mul_pow]
    field_simp [D.ne',C.ne',B.ne',J.ne',pi_ne_zero,(sqrt_pos.mpr J).ne']
    ring_nf;rw [show (2:ℝ)+n=n+2 by ring,K];ring
  rw [Q] at V
  calc _=((((n:ℝ)+3)*sqrt ((n:ℝ)+2)*d^2/(π^2*(cosh u)^(n+2)))*
       (π^2*(a d u)^(n+2)/(((n:ℝ)+2)*((n:ℝ)+3)*d^2*(b d u)^(n+2))):ℝ) *
       Complex.exp ((θ:ℂ)*Complex.I)^(n+2):=by push_cast;ring
      _=_:=by rw [V]
def ident (lam u θ:ℝ):ℂ:=((sqrt lam*sinh u/(2*π):ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
def gauge(n:ℕ)(lam d:ℝ)(β:ℂ):ℂ:=
  (((2*π/sqrt lam:ℝ):ℂ)*β/(d:ℂ))^(n+2)/(sqrt ((n:ℝ)+2):ℂ)
theorem dictionary(n:ℕ){lam d u:ℝ}(L:0<lam)(D:0<d)(U:0<u)(θ:ℝ):
    bulk n d u θ=gauge n lam d (ident lam u θ):=by
  rw [highest n D U];unfold gauge ident
  have E:(((2*π/sqrt lam:ℝ):ℂ)*((sqrt lam*sinh u/(2*π):ℝ):ℂ)*
      Complex.exp ((θ:ℂ)*Complex.I))/(d:ℂ)=((sinh u/d:ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I):=by
    push_cast;field_simp [show (sqrt lam:ℂ)≠0 by exact_mod_cast (sqrt_pos.mpr L).ne',show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero,show (d:ℂ)≠0 by exact_mod_cast D.ne']
  rw [←mul_assoc,E,mul_pow];push_cast;ring
#print axioms highest
#print axioms dictionary
end AdS5CFT4.Localization.SurfaceDictionary
