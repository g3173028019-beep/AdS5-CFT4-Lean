import AdS5CFT4.Gauge.RelaxedHydroEnergy
import AdS5CFT4.Gauge.RelaxedHydroCharacteristic
import Mathlib.Analysis.Complex.Basic
/-! Actual Fourier mode stability of the selected rest-frame transient
effective equations. Split both real and imaginary parts of e^(s t+ikx);
the spatial flux cancels exactly. No full SYM or bulk spectral theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro.Plane
open Complex
def realPart(a:Plane ℂ):Plane ℝ:=
  ⟨a.e.re,a.v.re,a.vy.re,a.vz.re,a.p.re,a.qy.re,a.qz.re,a.d.re,a.t.re⟩
def imagPart(a:Plane ℂ):Plane ℝ:=
  ⟨a.e.im,a.v.im,a.vy.im,a.vz.im,a.p.im,a.qy.im,a.qz.im,a.d.im,a.t.im⟩
def mix (c d:ℝ)(a b:Plane ℝ):Plane ℝ:=
  ⟨c*a.e+d*b.e,c*a.v+d*b.v,c*a.vy+d*b.vy,c*a.vz+d*b.vz,
    c*a.p+d*b.p,c*a.qy+d*b.qy,c*a.qz+d*b.qz,c*a.d+d*b.d,c*a.t+d*b.t⟩

theorem physical_fourier_rows (w η τ k:ℝ)(s:ℂ)(z:Plane ℂ)
    (h:blockRows (w:ℂ) (η:ℂ) (τ:ℂ) z (scale s z) (scale (I*(k:ℂ)) z)):
    blockRows w η τ z.realPart (mix s.re (-s.im) z.realPart z.imagPart)
        (scale (-k) z.imagPart) ∧
    blockRows w η τ z.imagPart (mix s.re s.im z.imagPart z.realPart)
        (scale k z.realPart) :=by
  rcases h with ⟨E,V,P,Y,Q,Z,R,D,T⟩
  have RE:=congrArg Complex.re E;have RV:=congrArg Complex.re V;have RP:=congrArg Complex.re P
  have RY:=congrArg Complex.re Y;have RQ:=congrArg Complex.re Q;have RZ:=congrArg Complex.re Z
  have RR:=congrArg Complex.re R;have RD:=congrArg Complex.re D;have RT:=congrArg Complex.re T
  have IE:=congrArg Complex.im E;have IV:=congrArg Complex.im V;have IP:=congrArg Complex.im P
  have IY:=congrArg Complex.im Y;have IQ:=congrArg Complex.im Q;have IZ:=congrArg Complex.im Z
  have IR:=congrArg Complex.im R;have ID:=congrArg Complex.im D;have IT:=congrArg Complex.im T
  norm_num [scale,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] at RE RV RP RY RQ RZ RR RD RT IE IV IP IY IQ IZ IR ID IT
  constructor <;>unfold blockRows
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>simp [realPart,imagPart,mix,scale]
    · linear_combination RE
    · linear_combination RV
    · linear_combination RP
    · linear_combination RY
    · linear_combination RQ
    · linear_combination RZ
    · linear_combination RR
    · linear_combination RD
    · linear_combination RT
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>simp [realPart,imagPart,mix,scale]
    · linear_combination IE
    · linear_combination IV
    · linear_combination IP
    · linear_combination IY
    · linear_combination IQ
    · linear_combination IZ
    · linear_combination IR
    · linear_combination ID
    · linear_combination IT

theorem paired_energy {w η τ:ℝ}(hw:w≠0)(hη:η≠0)(σ ω k:ℝ)(a b:Plane ℝ)
    (ha:blockRows w η τ a (mix σ (-ω) a b) (scale (-k) b))
    (hb:blockRows w η τ b (mix σ ω b a) (scale k a)):
    2*σ*(energy w η τ a+energy w η τ b)= -(a.squareP+b.squareP)/(2*η):=by
  have A:=actual_energy_balance hw hη a _ _ ha
  have B:=actual_energy_balance hw hη b _ _ hb
  have H:2*σ*(energy w η τ a+energy w η τ b)=
      work w η τ a (mix σ (-ω) a b)+a.fluxWork (scale (-k) b)+
      (work w η τ b (mix σ ω b a)+b.fluxWork (scale k a)):=by
    unfold energy squareP work mix fluxWork scale
    ring
  have X:work w η τ a (mix σ (-ω) a b)+a.fluxWork (scale (-k) b)+
      (work w η τ b (mix σ ω b a)+b.fluxWork (scale k a))= -(a.squareP+b.squareP)/(2*η):=by
    rw [A,B];ring
  rw [X] at H
  exact H

theorem zero_of_components(a:Plane ℝ)(e:a.e=0)(v:a.v=0)(vy:a.vy=0)(vz:a.vz=0)
    (p:a.p=0)(qy:a.qy=0)(qz:a.qz=0)(d:a.d=0)(t:a.t=0):a=zero ℝ:=by
  cases a
  simp_all only [zero]

/-- Positive energy excludes every exponentially growing nonzero
physical plane mode, for each real k in this model. -/
theorem nonzero_mode_energy {w η τ:ℝ}(hw:0<w)(hη:0<η)(hτ:0<τ)(a:Plane ℝ)(ha:a≠zero ℝ):
    0<energy w η τ a:=by
  have P:=energy_nonnegative hw hη hτ a
  by_contra hn
  have eq:energy w η τ a=0:=le_antisymm (le_of_not_gt hn) P
  unfold energy squareP at eq
  have A:0≤a.e^2/(3*w):=by positivity
  have B:0≤w*(a.v^2+a.vy^2+a.vz^2):=by positivity
  have C:0≤τ/(2*η)*(3/2*a.p^2+2*(a.qy^2+a.qz^2+a.d^2+a.t^2)):=by positivity
  have ae:a.e^2/(3*w)=0:=by linarith
  have bv:w*(a.v^2+a.vy^2+a.vz^2)=0:=by linarith
  have cp:τ/(2*η)*(3/2*a.p^2+2*(a.qy^2+a.qz^2+a.d^2+a.t^2))=0:=by linarith
  have ae':a.e=0:=by
    have H: a.e^2=0:=(div_eq_zero_iff.mp ae).resolve_right (by positivity)
    nlinarith only [H]
  have bv':a.v^2+a.vy^2+a.vz^2=0:=(mul_eq_zero.mp bv).resolve_left hw.ne'
  have cp':3/2*a.p^2+2*(a.qy^2+a.qz^2+a.d^2+a.t^2)=0:=(mul_eq_zero.mp cp).resolve_left (by positivity)
  have v:a.v=0:=by nlinarith only [bv',sq_nonneg a.vy,sq_nonneg a.vz]
  have vy:a.vy=0:=by nlinarith only [bv',sq_nonneg a.v,sq_nonneg a.vz]
  have vz:a.vz=0:=by nlinarith only [bv',sq_nonneg a.v,sq_nonneg a.vy]
  have p:a.p=0:=by nlinarith only [cp',sq_nonneg a.qy,sq_nonneg a.qz,sq_nonneg a.d,sq_nonneg a.t]
  have qy:a.qy=0:=by nlinarith only [cp',sq_nonneg a.p,sq_nonneg a.qz,sq_nonneg a.d,sq_nonneg a.t]
  have qz:a.qz=0:=by nlinarith only [cp',sq_nonneg a.p,sq_nonneg a.qy,sq_nonneg a.d,sq_nonneg a.t]
  have d:a.d=0:=by nlinarith only [cp',sq_nonneg a.p,sq_nonneg a.qy,sq_nonneg a.qz,sq_nonneg a.t]
  have t:a.t=0:=by nlinarith only [cp',sq_nonneg a.p,sq_nonneg a.qy,sq_nonneg a.qz,sq_nonneg a.d]
  apply ha
  exact zero_of_components a ae' v vy vz p qy qz d t

theorem no_growing_mode {w η τ:ℝ}(hw:0<w)(hη:0<η)(hτ:0<τ)(k:ℝ)(s:ℂ)(z:Plane ℂ)
    (nonzero:z.realPart≠zero ℝ ∨ z.imagPart≠zero ℝ)
    (h:blockRows (w:ℂ) (η:ℂ) (τ:ℂ) z (scale s z) (scale (I*(k:ℂ)) z)):s.re≤0:=by
  obtain ⟨a,b⟩:=physical_fourier_rows w η τ k s z h
  have E:=paired_energy hw.ne' hη.ne' s.re s.im k z.realPart z.imagPart a b
  have hp:0<energy w η τ z.realPart+energy w η τ z.imagPart:=by
    rcases nonzero with H|H
    · exact add_pos_of_pos_of_nonneg (nonzero_mode_energy hw hη hτ _ H) (energy_nonnegative hw hη hτ _)
    · exact add_pos_of_nonneg_of_pos (energy_nonnegative hw hη hτ _) (nonzero_mode_energy hw hη hτ _ H)
  have hn:0≤(z.realPart.squareP+z.imagPart.squareP)/(2*η):=by unfold squareP;positivity
  by_contra hs
  have hs':0<s.re:=lt_of_not_ge hs
  have G:=mul_pos (mul_pos (by norm_num:0<(2:ℝ)) hs') hp
  rw [E,neg_div] at G
  exact (neg_nonpos.mpr hn).not_gt G
#print axioms physical_fourier_rows
#print axioms paired_energy
#print axioms no_growing_mode
end AdS5CFT4.Gauge.RelaxedHydro.Plane
