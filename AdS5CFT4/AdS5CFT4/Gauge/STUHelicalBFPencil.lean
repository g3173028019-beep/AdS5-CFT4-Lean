import AdS5CFT4.Gauge.STUHelicalBFSchur
import AdS5CFT4.Gauge.STUHelicalBFCharge
/-! Nakamura–Ooguri–Park arXiv:0911.0679 §5.2 (5.9),(5.10),
planar a₂=0. The separated genuine helicity equations
(literature physics input) act on f₁,f₂,f₃,dK. Re-express every row
in the independently computed orthonormal electric normalization.
R is the AdS₂ radius and k here is dimensionless signed momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR
open scoped BigOperators

def originalTop(X E f:Vec)(m2 k z:ℝ)(i:Fin 3):ℝ:=
  (m2-k^2)*f i-X i^2*k*∑j:Fin 3,S E i j*f j+E i*z

def originalBottom(X E f:Vec)(m2 k z:ℝ):ℝ:=
  m2*(E 0/X 0^2*f 0+E 1/X 1^2*f 1+E 2/X 2^2*f 2)+(m2-k^2)*z

def radius(Q:Charge)(h:ℝ):ℝ:=sqrt (radius2 Q h)
theorem R_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<radius Q h:=
  sqrt_pos.mpr (radius_positive hp qp)

theorem E_binding {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Ephys Q h i=Xphys Q h i*unitE Q h i/radius Q h:=by
  unfold unitE radius
  field_simp [(sqrt_pos.mpr (radius_positive hp qp)).ne',(X_positive hp qp i).ne'] <;>ring

theorem offdiag_binding(X e x:Vec)(R:ℝ)(XR:X 0*X 1*X 2=1)(Rp:0<R)(i:Fin 3):
    X i*(∑j:Fin 3,S (fun j=>X j*e j/R) i j*(X j*x j))=
      (∑j:Fin 3,S e i j*x j)/R:=by
  fin_cases i <;>norm_num [S,Fin.sum_univ_three] <;>field_simp [Rp.ne']
  · linear_combination (e 2*x 1+e 1*x 2)*XR
  · linear_combination (e 2*x 0+e 0*x 2)*XR
  · linear_combination (e 1*x 0+e 0*x 1)*XR
-- Each row has a different pair of complementary labels; instantiate
-- them in the original matrix binding rather than any equal-charge limit.

theorem row_binding(X E e x:Vec)(R ell k z:ℝ)(Xp:∀i,0<X i)
    (XR:X 0*X 1*X 2=1)(Rp:0<R)(bind:∀i,E i=X i*e i/R)(i:Fin 3):
    originalTop X E (fun j=>X j*x j) (ell/R^2) (k/R) (z/R) i=
      X i/R^2*canonicalTop e x ell k z i:=by
  have EEq:E=(fun i=>X i*e i/R):=funext bind
  rw [EEq]
  unfold originalTop canonicalTop
  have O:=offdiag_binding X e x R XR Rp i
  have Xn: X i≠0:=(Xp i).ne'
  have OO:(∑j:Fin 3,S (fun j=>X j*e j/R) i j*(X j*x j))=
      (∑j:Fin 3,S e i j*x j)/(R*X i):=by
    apply (eq_div_iff (mul_ne_zero Rp.ne' Xn)).mpr
    apply (eq_div_iff Rp.ne').mp at O
    linear_combination O
  rw [OO]
  field_simp [Rp.ne',Xn] <;>ring

theorem bottom_binding(X E e x:Vec)(R ell k z:ℝ)(Xp:∀i,0<X i)(Rp:0<R)
    (bind:∀i,E i=X i*e i/R):
    originalBottom X E (fun j=>X j*x j) (ell/R^2) (k/R) (z/R)=
      canonicalBottom e x ell k z/R^3:=by
  unfold originalBottom canonicalBottom dot
  rw [bind 0,bind 1,bind 2]
  field_simp [Rp.ne',(Xp 0).ne',(Xp 1).ne',(Xp 2).ne'] <;>ring

/-- Physical spectral exclusion from the actual dimensionful equations.
All finite regular extremal STU charge ratios and all signed physical
spatial momenta k are admitted. BF is strict, including k=0. -/
theorem original_no_BF {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(f:Vec)(m2 k z:ℝ)
    (BF:m2≤ -1/(4*radius2 Q h))
    (top:∀i,originalTop (Xphys Q h) (Ephys Q h) f m2 k z i=0)
    (bottom:originalBottom (Xphys Q h) (Ephys Q h) f m2 k z=0):
    f=(fun _=>0) ∧ z=0:=by
  let R:=radius Q h
  let X:=Xphys Q h
  let E:=Ephys Q h
  let e:=unitE Q h
  let x:Vec:=fun i=>f i/X i
  let u:= -m2*R^2
  let k0:=k*R
  let z0:=z*R
  have Rp:0<R:=R_positive hp qp
  have Xp(i:Fin 3):0<X i:=X_positive hp qp i
  have R2:R^2=radius2 Q h:=sq_sqrt (radius_positive hp qp).le
  have U:1/4≤u:=by
    change 1/4≤ -m2*R^2
    rw [R2]
    have H:0<radius2 Q h:=radius_positive hp qp
    have B: m2*(4*radius2 Q h)≤ -1:=(le_div_iff₀ (by positivity:0<4*radius2 Q h)).mp BF
    linarith
  have Fa:(fun i=>X i*x i)=f:=by
    funext i;unfold x;field_simp [(Xp i).ne']
  have M: -u/R^2=m2:=by unfold u;field_simp [Rp.ne']
  have K:k0/R=k:=by unfold k0;field_simp [Rp.ne']
  have Z:z0/R=z:=by unfold z0;field_simp [Rp.ne']
  have T(i:Fin 3):canonicalTop e x (-u) k0 z0 i=0:=by
    have A:=row_binding X E e x R (-u) k0 z0 Xp (X_product hp qp) Rp (E_binding hp qp) i
    rw [Fa,M,K,Z,top i] at A
    exact (mul_eq_zero.mp A.symm).resolve_left (div_pos (Xp i) (sq_pos_of_pos Rp)).ne'
  have B:canonicalBottom e x (-u) k0 z0=0:=by
    have A:=bottom_binding X E e x R (-u) k0 z0 Xp Rp (E_binding hp qp)
    rw [Fa,M,K,Z,bottom] at A
    exact (div_eq_zero_iff.mp A.symm).resolve_right (pow_ne_zero _ Rp.ne')
  obtain ⟨N,P⟩:=electric_constraints hp qp ext
  obtain ⟨H,Z0⟩:=canonical_no_BF e x u k0 z0 U N P T B
  constructor
  · rw [←Fa,H]
    funext i;simp
  · exact (mul_eq_zero.mp Z0).resolve_right Rp.ne'

#print axioms row_binding
#print axioms bottom_binding
#print axioms original_no_BF
end AdS5CFT4.Gauge.STUHelicalBF
