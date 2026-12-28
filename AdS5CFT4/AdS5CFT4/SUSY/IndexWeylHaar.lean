import AdS4CFT3.D4FluxIndexHaarProjection
import Mathlib.LinearAlgebra.Vandermonde
/-! # One-node finite-colour gauge projection of the N=4 index
Only the generic product-torus unit Fourier integral from the 4/3 archive
is reused. There is one gauge node, no GNO fluxes and no CS weight.
The Weyl integration formula and the standard matrix integral for the
protected trace are group/QFT inputs. In rank two the SU(2) Jacobian is
kept: flat torus projection alone would wrongly retain Cartan letters.
Center-neutral adjoint insertions permit the normalized U(N) Weyl integral.
-/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace AdS5CFT4.SUSY.IndexHaar
open AdS4CFT3.D4FluxIndexHaarProjection
open AdS4CFT3.RankOneBF (ch)
abbrev Tor (N:ℕ):=Holonomy (Fin N)
def adj {N:ℕ}(n:ℤ)(x:Tor N):ℂ:= (∑i,∑j,character (edge i j n) x)-1
def vander {N:ℕ}(x:Tor N):ℂ:=(Matrix.vandermonde fun i↦ch 1 (x i)).det
def density {N:ℕ}(x:Tor N):ℂ:=vander x*starRingEnd ℂ (vander x)/(N.factorial:ℂ)
def project {N:ℕ}(F:Tor N→ℂ):=∫x,density x*F x ∂probability (Fin N)
theorem diagonal {N:ℕ}(n:ℤ)(x:Tor N):
    adj n x=(∑i,ch n (x i))*(∑j,ch (-n) (x j))-1:=by
  unfold adj;simp_rw [at_edge,AdS4CFT3.RankOneBF.ch_sub];simp only [Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]
def mode(n:ℤ)(x:Tor 2):ℂ:=character (edge 0 1 n) x
theorem zero_mode(x:Tor 2):mode 0 x=1:=by simp [mode,at_edge,AddCircle.fourier_zero]
theorem mul_mode(i j:ℤ)(x:Tor 2):mode i x*mode j x=mode (i+j) x:=by
  simp [mode,at_edge,AddCircle.fourier_add]
theorem int_mode(n:ℤ):Integrable (mode n) (probability (Fin 2)):= integrable _
theorem flat(n:ℤ):(∫x,mode n x ∂probability (Fin 2))=if n=0 then 1 else 0:=by
  change (∫x,character (edge 0 1 n) x ∂probability (Fin 2))=_
  rw [mean]
  have H:edge (0:Fin 2) 1 n=0 ↔ n=0:=by
    constructor
    · intro h;have T:=congrFun h 0;simpa [edge,atom] using T
    · rintro rfl;simp [edge,atom]
  simp [H]
theorem adj_two (n:ℤ)(x:Tor 2):adj n x=1+mode n x+mode (-n) x:=by
  simp only [adj,Fin.sum_univ_two,at_edge,mode,sub_self,AddCircle.fourier_eval_zero]
  rw [show x 1-x 0= -(x 0-x 1) by abel,AdS4CFT3.RankOneBF.ch_neg];ring
theorem inv_ch (n:ℤ)(z:AdS4CFT3.RankOneBF.T):starRingEnd ℂ (ch n z)=ch (-n) z:=by
  exact AddCircle.fourier_neg.symm
theorem weyl_two (x:Tor 2):density x=(2-mode 1 x-mode (-1) x)/2:=by
  have P(i:Fin 2):ch 1 (x i)*ch (-1) (x i)=1:=by
    rw [←AddCircle.fourier_add];norm_num [AddCircle.fourier_zero]
  simp only [density,vander,Matrix.det_fin_two,Matrix.vandermonde_apply,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,mul_one,map_sub,inv_ch,mode,at_edge,AdS4CFT3.RankOneBF.ch_sub,neg_neg]
  change (_:ℂ)/2=_
  linear_combination (norm:=ring_nf) (P 1 + P 0)/2
def coeff(n:ℤ):ℂ:=(if n=0 then 1 else 0)-((if n=1 then 1 else 0)+(if n= -1 then 1 else 0))/2
theorem project_mode(n:ℤ):project (mode n)=coeff n:=by
  have F(x:Tor 2):density x*mode n x=mode n x-(mode (n-1) x+mode (n+1) x)/2:=by
    rw [weyl_two];rw [show n-1= -1+n by omega,show n+1=1+n by omega,←mul_mode,←mul_mode];ring
  unfold project;simp_rw [F]
  rw [integral_sub (int_mode n) (show Integrable (fun x:Tor 2↦(mode (n-1) x+mode (n+1) x)/2) _ from ((int_mode (n-1)).add (int_mode (n+1))).div_const 2),integral_div,integral_add (int_mode _) (int_mode _),flat,flat,flat]
  simp [coeff,show n-1=0 ↔ n=1 by omega,show n+1=0 ↔ n= -1 by omega]
def evalL (l:List ℤ)(x:Tor 2):ℂ:=(l.map fun n↦mode n x).sum
def prodL(l k:List ℤ):List ℤ:=l.flatMap (fun i↦k.map (i+·))
theorem shift(i:ℤ)(l:List ℤ)(x:Tor 2):evalL (l.map (i+·)) x=mode i x*evalL l x:=by
  induction l with
  | nil=>simp [evalL]
  | cons n l h=>simp only [List.map_cons,evalL,List.sum_cons] at h ⊢;rw [h,←mul_mode];ring
theorem product(l k:List ℤ)(x:Tor 2):evalL (prodL l k) x=evalL l x*evalL k x:=by
  induction l with
  | nil=>simp [prodL,evalL]
  | cons n l h=>
    change evalL ((k.map (n+·))++prodL l k) x=_
    rw [show ∀a b:List ℤ,evalL (a++b) x=evalL a x+evalL b x by simp [evalL],shift,h]
    simp [evalL,add_mul]
theorem integrable_density_mode(n:ℤ):Integrable (fun x:Tor 2↦density x*mode n x) (probability (Fin 2)):=by
  have h(i:ℤ):Continuous (mode i):=cont _
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  simp_rw [weyl_two];fun_prop (disch:=exact h _)
theorem projection(l:List ℤ):project (evalL l)=(l.map coeff).sum:=by
  have L(k:List ℤ):Integrable (fun x:Tor 2↦density x*evalL k x) (probability (Fin 2)):=by
    induction k with
    | nil=>simp [evalL]
    | cons n l ih=>simp only [evalL,List.map_cons,List.sum_cons,mul_add] at ih ⊢;exact (integrable_density_mode n).add ih
  induction l with
  | nil=>simp [evalL,project]
  | cons n l h=>
    change (∫x,density x*(mode n x+evalL l x) ∂probability (Fin 2))=coeff n+(l.map coeff).sum
    simp_rw [mul_add];rw [integral_add (integrable_density_mode n) (L l),←h,←project_mode n];rfl
def frequencies(n:ℤ):List ℤ:=[0,n,-n]
theorem adj_modes(n:ℤ)(x:Tor 2):adj n x=evalL (frequencies n) x:=by rw [adj_two];simp [evalL,frequencies,zero_mode,add_assoc]
#print axioms weyl_two
#print axioms projection
end AdS5CFT4.SUSY.IndexHaar
