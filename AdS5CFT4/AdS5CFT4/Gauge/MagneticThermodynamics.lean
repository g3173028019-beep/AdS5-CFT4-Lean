import AdS5CFT4.Gauge.MagneticEinstein
import AdS5CFT4.Gauge.MagneticBrownHenneaux
import AdS5CFT4.Moduli.D3Newton

/-! # Thermal magnetic IR central charge from two independent geometrical readouts
The 3D Einstein coefficient is reduced on a finite flat transverse torus.
The BTZ Killing nonaffinity and actual horizon determinant give the thermal
entropy density. At fixed physical B_R these obey the 2D Cardy density
relation with the independently measured residual-diffeomorphism anomaly.
Only a leading two-derivative magnetic IR claim, not the whole black brane. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticBTZ
open Matrix MeasureTheory Real AdS5CFT4.Moduli
open scoped BigOperators Topology
def extArea (W X Y G R:ℝ):=∫x in (0:ℝ)..X,∫y in (0:ℝ)..Y,W*R/(16*π*G)
def single (W X Y G5 G3:ℝ):Prop:=∀R:ℝ,extArea W X Y G5 R=R/(16*π*G3)
theorem determinant_cube (u:Matrix J J ℝ) {W:ℝ} (p:0<W):
    sqrt |(Matrix.fromBlocks u (0:Matrix J P ℝ) 0 (W•(1:Matrix P P ℝ))).det|
      =W*sqrt |u.det|:=by
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,abs_mul,abs_of_nonneg (sq_nonneg W),Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq p.le,mul_comm]
theorem newton3 {W X Y G5 G3:ℝ} (w:0<W) (x:0<X) (y:0<Y) (g:0<G5) (h:0<G3):
    single W X Y G5 G3 ↔ G3=G5/(X*Y*W):=by
  have q (R:ℝ):extArea W X Y G5 R=X*Y*W*R/(16*π*G5):=by simp [extArea,intervalIntegral.integral_const,smul_eq_mul];ring
  unfold single;simp_rw [q];constructor
  · intro e;have d:=e 1;field_simp [g.ne',h.ne',pi_ne_zero] at d
    field_simp [x.ne',y.ne',w.ne'];linear_combination (norm:=ring_nf) d
  · rintro rfl R;field_simp [w.ne',x.ne',y.ne',g.ne',pi_ne_zero] <;>ring
def horizonMetric (ℓ H W:ℝ):Matrix J J ℝ:=diagonal ![W,W,(H/ℓ)^2]
def entropy (ℓ H W G:ℝ):=sqrt (horizonMetric ℓ H W).det/(4*G)
def temp (ℓ H:ℝ):=H/(2*π*ℓ^2)
theorem horizon_readout {ℓ H W:ℝ} (p:0<ℓ) (h:0<H) (w:0<W) (G:ℝ):
    f ℓ H H=0 ∧ (∀ k:J,C ℓ H H k 0 0=if k=0 then 2*π*temp ℓ H else 0) ∧
    entropy ℓ H W G=W*(H/ℓ)/(4*G):=by
  refine ⟨by simp [f],?_,?_⟩
  · intro k;rw [connection_coeff p h];fin_cases k <;>
      norm_num [chart,Black.symbols,f,d,temp] <;>field_simp [p.ne',pi_ne_zero] <;>ring
  · unfold entropy horizonMetric;rw [Matrix.det_diagonal,Fin.prod_univ_three]
    have q:0≤W*(H/ℓ):=by positivity
    rw [show ![W,W,(H/ℓ)^2] 0*![W,W,(H/ℓ)^2] 1*![W,W,(H/ℓ)^2] 2=(W*(H/ℓ))^2 by simp;ring,Real.sqrt_sq q]

theorem magnetic_dictionary {L ℓ H W X Y G5 G3 B:ℝ} (hL:0<L) (p:0<ℓ) (h:0<H) (w:0<W)
    (x:0<X) (y:0<Y) (g:0<G5) (h3:0<G3) (full:ecc L ℓ H W H (L*B)) (red:single W X Y G5 G3):
    BH.central ℓ G3/(X*Y)=L^3*|B|/(4*G5) ∧
      entropy ℓ H W G5/temp ℓ H=π/3*(BH.central ℓ G3/(X*Y)):=by
  have q:=(classified hL p w h).mp full
  have n:=(newton3 w x y g h3).mp red
  have sq:(sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
  have rt:0<sqrt (3:ℝ):=by positivity
  constructor
  · rw [BH.central,n,q.1,q.2];unfold longitudinal transverse;rw [abs_mul,abs_of_pos hL]
    field_simp [x.ne',y.ne',g.ne',rt.ne'];rw [sq];ring
  · rw [(horizon_readout p h w G5).2.2,BH.central,n];unfold temp
    field_simp [p.ne',h.ne',x.ne',y.ne',g.ne',w.ne',pi_ne_zero] <;>ring

theorem D3_central_per_area {gs α L G10 G5 r ℓ H W X Y G3 B:ℝ} (hg:0<gs) (hα:0<α) (hL:0<L)
    (h10:0<G10) (h5:0<G5) (hr:0<r) (N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4) (s5:EHZeroModeMatches L G10 G5)
    (p:0<ℓ) (h:0<H) (w:0<W) (x:0<X) (y:0<Y) (g:0<G3) (full:ecc L ℓ H W H (L*B))
    (red:single W X Y G5 G3):
    BH.central ℓ G3/(X*Y)=(N:ℝ)^2*|B|/(2*π) ∧ entropy ℓ H W G5/temp ℓ H=(N:ℝ)^2*|B|/6:=by
  have e:=D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib s5
  have d:=magnetic_dictionary hL p h w x y h5 g full red
  have c:BH.central ℓ G3/(X*Y)=(N:ℝ)^2*|B|/(2*π):=by
    rw [d.1];field_simp [pi_ne_zero,h5.ne'] at e ⊢;linear_combination (norm:=ring_nf) (abs B)/2*e
  exact ⟨c,by rw [d.2,c];field_simp [pi_ne_zero] <;>ring⟩
#print axioms horizon_readout
#print axioms magnetic_dictionary
#print axioms D3_central_per_area
end AdS5CFT4.Gauge.MagneticBTZ
