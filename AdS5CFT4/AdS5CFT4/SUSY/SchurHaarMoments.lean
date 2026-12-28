import AdS5CFT4.SUSY.SchurPELow
/-! Flavor-refined Schur PE at rank two requires genuine quartic and
mixed winding Haar moments. All are evaluated using the independently
checked compact Weyl torus integral, not unweighted zero Fourier mode. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open IndexHaar Finset MeasureTheory
open AdS4CFT3.D4FluxIndexHaarProjection
theorem mAC:project (fun x:Tor 2=>A x*C3 x)=0:=by
 have E:(fun x:Tor 2=>A x*C3 x)=evalL (prodL (frequencies 1) (frequencies 3)):=by
   ext x;rw [product];simp [A,C3,adj_modes]
 rw [E,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem mBB:project (fun x:Tor 2=>B x^2)=3:=by
 have E:(fun x:Tor 2=>B x^2)=evalL (prodL (frequencies 2) (frequencies 2)):=by
   ext x;rw [product];simp [B,adj_modes,pow_two]
 rw [E,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem mAAB:project (fun x:Tor 2=>A x^2*B x)=1:=by
 have E:(fun x:Tor 2=>A x^2*B x)=evalL (prodL (prodL (frequencies 1) (frequencies 1)) (frequencies 2)):=by
   ext x;rw [product,product];simp [A,B,adj_modes,pow_two]
 rw [E,projection];norm_num [prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem mA4:project (fun x:Tor 2=>A x^4)=3:=by
 let L:=prodL (frequencies 1) (frequencies 1)
 have E:(fun x:Tor 2=>A x^4)=evalL (prodL L L):=by
   ext x;dsimp [L];rw [product,product];simp [A,adj_modes];ring
 rw [E,projection];norm_num [L,prodL,frequencies,coeff,List.flatMap,List.sum_cons]
theorem mD:project S4=1:=by unfold S4;rw [single];norm_num [frequencies,coeff]
def MB(i:Fin 11)(x:Tor 2):ℂ:=
 ![A x,B x,C3 x,S4 x,A x^2,A x*B x,A x^3,A x*C3 x,B x^2,A x^2*B x,A x^4] i
theorem MB_cont(i:Fin 11):Continuous (MB i):=by
 have hA:Continuous A:=IndexCardy.adj_cont 1
 have hB:Continuous B:=IndexCardy.adj_cont 2
 have hC:Continuous C3:=IndexCardy.adj_cont 3
 have hD:Continuous S4:=IndexCardy.adj_cont 4
 fin_cases i
 · exact hA
 · exact hB
 · exact hC
 · exact hD
 · exact hA.pow 2
 · exact hA.mul hB
 · exact hA.pow 3
 · exact hA.mul hC
 · exact hB.pow 2
 · exact (hA.pow 2).mul hB
 · exact hA.pow 4
theorem MB_moment(i:Fin 11):project (MB i)=(![0,1,1,1,1,-1,1,0,3,1,3]:Fin 11→ℂ) i:=by
 fin_cases i
 · exact singles.1
 · exact singles.2.1
 · exact singles.2.2
 · exact mD
 · exact square
 · exact mixed
 · exact cube
 · exact mAC
 · exact mBB
 · exact mAAB
 · exact mA4
theorem proj_linear {n:ℕ}(F:Fin n→Tor 2→ℂ)(v:Fin n→ℂ)(H:∀i,Continuous (F i)):
 project (fun x=>∑i,v i*F i x)=∑i,v i*project (F i):=by
 unfold project
 simp_rw [mul_sum]
 rw [integral_finsetSum]
 · apply sum_congr rfl;intro i _
   rw [←integral_const_mul];congr 1;funext x;ring
 · intro i _
   apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
   exact IndexSmall.weight_cont.mul ((H i).const_mul _)
#print axioms mA4
#print axioms mAAB
#print axioms proj_linear
end AdS5CFT4.SUSY.Schur
