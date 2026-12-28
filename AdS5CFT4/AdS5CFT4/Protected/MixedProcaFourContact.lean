import AdS5CFT4.Protected.MixedProcaExchangeBoundary
import AdS5CFT4.Protected.BFExchangeSchwinger
/-! Actual mixed Proca four-point pairing reduced to four *ordinary*
shifted scalar contact integrals with absolute convergence. The
charges are (2,p,2,p); no equal-weight approximation. For p>2 the
base integrand is bounded by a three-point (p−1,2,p−1) contact,
using the proven K₁(a)K₁(e) distance bound. For p=2 use the older
true BF exchange. This is the exchange response constructed by
our explicit local Green solution, not yet a global Green uniqueness
or complete IIB four-point theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed
open Real MeasureTheory Filter Contact Four
open scoped Topology
lemma contracted(n:ℕ){x a b c e:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0)(he:e 0=0):
 inner5 (potential n a b x) (current n c e x)=
 weight n a b x*(K x c)^2*(K x e)^(n+2)/(((n:ℝ)+2)*Q a b)*
 (-2*Q a c*K x a*K x c+((n:ℝ)+2)*Q a e*K x a*K x e+
   2*Q b c*K x b*K x c-((n:ℝ)+2)*Q b e*K x b*K x e):=by
 have E(i:I):potential n a b x i*current n c e x i=
  (weight n a b x*(K x c)^2*(K x e)^(n+2)/(2*((n:ℝ)+2)*Q a b))*
  (2*(v x a i*v x c i)-((n:ℝ)+2)*(v x a i*v x e i)-
   2*(v x b i*v x c i)+((n:ℝ)+2)*(v x b i*v x e i)):=by
   rw [current_read n hz hc he i];unfold potential diffV;ring
 unfold inner5
 simp_rw [E,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 simp only [←Finset.mul_sum]
 change _*(2*inner5 (v x a) (v x c)-((n:ℝ)+2)*inner5 (v x a) (v x e)-
   2*inner5 (v x b) (v x c)+((n:ℝ)+2)*inner5 (v x b) (v x e))=_
 rw [gradient_dot hz ha hc,gradient_dot hz ha he,gradient_dot hz hb hc,gradient_dot hz hb he]
 by_cases H:Q a b=0
 · simp [H]
 · have hp:((n:ℝ)+2)≠0:=by positivity
   field_simp [H,hp] <;>ring
def base(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*Kraw 1 X.1 X.2 a*(Kraw 1 X.1 X.2 b)^(n+1)*
 (Kraw 1 X.1 X.2 c)^2*(Kraw 1 X.1 X.2 e)^(n+2)
def mark(n:ℕ)(a b c e i j:E4)(X:Point 4):ℝ:=Derivative.eta i j X*base n a b c e X
def originalDensity(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*
 inner5 (potential n (coord 0 a) (coord 0 b) (coord X.1 X.2))
 (current n (coord 0 c) (coord 0 e) (coord X.1 X.2))
def exchange(n:ℕ)(a b c e:E4):ℝ:=∫ X,originalDensity n a b c e X ∂halfSpace 4
lemma density_actual(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 originalDensity n a b c e X=
 (1/(((n:ℝ)+2)*dist a b^2))*(-2*mark n a b c e a c X+((n:ℝ)+2)*mark n a b c e a e X+
   2*mark n a b c e b c X-((n:ℝ)+2)*mark n a b c e b e X):=by
 unfold originalDensity
 rw [contracted n hz (coord0 0 a) (coord0 0 b) (coord0 0 c) (coord0 0 e)]
 simp only [weight,mark,base,Derivative.eta]
 simp only [qcoord,scalar_leg,coord0,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 simp only [Kraw,rpow_one,den,add_comm (X.1^2)]
 ring
lemma base_pos(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):0<base n a b c e X:=by unfold base Kraw;positivity
private def tripleData(n:ℕ)(h:0<n):Data 4:=⟨1,1,n,by norm_num,by norm_num,by exact_mod_cast h,by norm_num;positivity⟩
lemma base_L1(n:ℕ){a b c e:E4}(h:separated a b c e):Integrable (base n a b c e) (halfSpace 4):=by
 rcases h with ⟨ab,ac,ae,bc,be,ce⟩
 by_cases N:n=0
 · subst n
   have H:separated c a e b:=⟨ac.symm,ce,bc.symm,ae,ab,be.symm⟩
   apply (BFExchange.densityL1 H).congr
   filter_upwards [Derivative.positive_height] with X hz
   unfold BFExchange.exchangeDensity base
   simp only [Kraw,rpow_two,rpow_one,pow_one,zero_add]
   ring
 · have np:0<n:=by omega
   let dd:=tripleData n np
   have H:=full_integrable dd bc ce be
   apply (H.const_mul ((dist a e^2)⁻¹)).mono' (by unfold base Kraw;fun_prop)
   filter_upwards [Derivative.positive_height] with X hz
   have E:0<dist a e^2:=by positivity [dist_pos.mpr ae]
   rw [Real.norm_of_nonneg (base_pos n a b c e hz).le]
   apply (le_inv_mul_iff₀ E).2
   have T:dist a e^2*base n a b c e X=Derivative.eta a e X*fullDensity dd b c e X:=by
      unfold base Derivative.eta fullDensity
      have da:dd.a=(n+1:ℕ):=by dsimp [dd,tripleData,Data.a];push_cast;ring
      have db:dd.b=2:=by norm_num [dd,tripleData,Data.b]
      have dc:dd.c=(n+1:ℕ):=da
      rw [da,db,dc]
      simp only [Kraw,rpow_one,rpow_two,rpow_natCast,den,Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num,add_comm (X.1^2)]
      rw [pow_succ _ (n+1)]
      ring
   rw [T]
   exact (mul_le_mul_of_nonneg_right (Derivative.eta_le a e hz) (by unfold fullDensity Kraw;positivity)).trans_eq (one_mul _)
lemma mark_L1(n:ℕ){a b c e:E4}(h:separated a b c e)(i j:E4):
 Integrable (mark n a b c e i j) (halfSpace 4):=by
 apply (base_L1 n h).mono' (by unfold mark base Derivative.eta den Kraw;fun_prop)
 filter_upwards [Derivative.positive_height] with X hz
 have E:0≤Derivative.eta i j X:=by unfold Derivative.eta den;positivity
 rw [mark,Real.norm_of_nonneg (mul_nonneg E (base_pos n a b c e hz).le)]
 exact (mul_le_mul_of_nonneg_right (Derivative.eta_le i j hz) (base_pos n a b c e hz).le).trans_eq (one_mul _)
/-- Finite, absolutely integrable, shifted D-function combination
of the actual mixed massive vector inverse and original current. -/
theorem complete_contact(n:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (originalDensity n a b c e) (halfSpace 4) ∧
 exchange n a b c e=
 (1/(((n:ℝ)+2)*dist a b^2))*(-2*(∫ X,mark n a b c e a c X ∂halfSpace 4)+
  ((n:ℝ)+2)*(∫ X,mark n a b c e a e X ∂halfSpace 4)+
  2*(∫ X,mark n a b c e b c X ∂halfSpace 4)-((n:ℝ)+2)*(∫ X,mark n a b c e b e X ∂halfSpace 4)):=by
 have A:Integrable (fun X=>-2*mark n a b c e a c X) (halfSpace 4):=(mark_L1 n h a c).const_mul _
 have B:Integrable (fun X=>((n:ℝ)+2)*mark n a b c e a e X) (halfSpace 4):=(mark_L1 n h a e).const_mul _
 have C:Integrable (fun X=>2*mark n a b c e b c X) (halfSpace 4):=(mark_L1 n h b c).const_mul _
 have D:Integrable (fun X=>((n:ℝ)+2)*mark n a b c e b e X) (halfSpace 4):=(mark_L1 n h b e).const_mul _
 have E:=(((A.add B).add C).sub D).const_mul (1/(((n:ℝ)+2)*dist a b^2))
 have F:originalDensity n a b c e =ᵐ[halfSpace 4] fun X=>
    (1/(((n:ℝ)+2)*dist a b^2))*(-2*mark n a b c e a c X+((n:ℝ)+2)*mark n a b c e a e X+2*mark n a b c e b c X-((n:ℝ)+2)*mark n a b c e b e X):=Derivative.positive_height.mono (fun X hz=>density_actual n a b c e hz)
 constructor
 · apply E.congr
   filter_upwards [F] with X hh
   exact hh.symm
 · rw [exchange,integral_congr_ae F,integral_const_mul]
   have L:=integral_sub ((A.add B).add C) D
   have J:=integral_add (A.add B) C
   have K:=integral_add A B
   simp only [Pi.add_apply,Pi.sub_apply] at L J K
   rw [L,J,K]
   simp only [integral_const_mul]
-- Each marked term is exactly a conventional unequal-weight D-function
-- density, with the indicated pair distances factored outside.
def weightedDensity(A B C D:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*
 (Kraw 1 X.1 X.2 a)^A*(Kraw 1 X.1 X.2 b)^B*(Kraw 1 X.1 X.2 c)^C*(Kraw 1 X.1 X.2 e)^D
lemma weighted_standard(A B C D:ℕ)(a b c e:E4)(X:Point 4):
 weightedDensity A B C D a b c e X=X.1^(-(5:ℝ))*
 Kraw A X.1 X.2 a*Kraw B X.1 X.2 b*Kraw C X.1 X.2 c*Kraw D X.1 X.2 e:=by
 unfold weightedDensity Kraw
 simp only [rpow_one,rpow_natCast]
theorem ordinary_D_marks(n:ℕ)(a b c e:E4)(X:Point 4):
 mark n a b c e a c X=dist a c^2*weightedDensity 2 (n+1) 3 (n+2) a b c e X ∧
 mark n a b c e a e X=dist a e^2*weightedDensity 2 (n+1) 2 (n+3) a b c e X ∧
 mark n a b c e b c X=dist b c^2*weightedDensity 1 (n+2) 3 (n+2) a b c e X ∧
 mark n a b c e b e X=dist b e^2*weightedDensity 1 (n+2) 2 (n+3) a b c e X:=by
 unfold weightedDensity mark base Derivative.eta den Kraw
 simp only [rpow_natCast,rpow_one,Nat.cast_ofNat,add_comm (X.1^2),pow_succ _ (n+2),pow_succ _ (n+1)]
 exact ⟨by ring,by ring,by ring,by ring⟩

end AdS5CFT4.Protected.Witten.VectorExchange.Mixed
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.complete_contact

#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.ordinary_D_marks
