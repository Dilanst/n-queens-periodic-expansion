import ReinasPuente.DiagramasMeta
import ReinasCoste.Red
import ReinasNewton.Criterio
import ReinasNewton.Producto
import ReinasExistencia.Ruta

/-!
# De la malla de cada diagrama a la fila física

Se usan el pliegue de momentos de Newton y los cortes de ReinasExistencia.
Los conjuntos finitos de diagramas son los de ReinasCoste.Red. Los productos
de marcas respetan el orden de la composición, incluidas las repeticiones.
-/

namespace ReinasPuente
open Finset ReinasConjunto ReinasExistencia ReinasFila.Fisico ReinasEnergia
open ReinasCoste ReinasNewton
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500

namespace PuenteMalla

def Serie (f : ℕ → ℝ) : Prop := ∀ p : ℕ, ∃ a, Corte f a p

variable {f g : ℕ → ℝ}

/-- Un periodo común por producto basta. No es necesario uniformar todos los grados. -/
theorem ciclicaProducto (hf : Ciclica f) (hg : Ciclica g) :
    Ciclica (fun n => f n * g n) := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  refine ⟨q*p,Nat.mul_pos hq hp,?_⟩
  intro n
  have h := repeticionMalla hg p n
  rw [Nat.mul_comm p q] at h
  exact congrArg₂ (· * ·) (repeticionMalla hf q n) h

theorem escalaCorte {a : ℕ → ℕ → ℝ} {p : ℕ} (hf : Ciclica f) (hg : Corte g a p) :
    Corte (fun n => f n * g n) (fun i n => f n * a i n) p := by
  refine ⟨fun i hi => ciclicaProducto hf (hg.1 i hi),?_⟩
  obtain ⟨B,hB,hb⟩ := cotaCiclica hf
  obtain ⟨C,N,hC,hc⟩ := hg.2
  refine ⟨B*C,N,mul_nonneg hB hC,?_⟩
  intro n hn hp
  have hs : sumaMalla (fun i n => f n * a i n) p n = f n * sumaMalla a p n := by
    simp only [sumaMalla,mul_sum,mul_div_assoc]
  dsimp only
  rw [hs,← mul_sub,abs_mul,mul_div_assoc]
  exact mul_le_mul (hb n) (hc n hn hp) (abs_nonneg _) hB

theorem constante (c : ℝ) : Serie (fun _ => c) := by
  intro p
  let a : ℕ → ℕ → ℝ := fun i _ => if i = 0 then c else 0
  refine ⟨a,fun i _ => ⟨1,by decide,fun _ => rfl⟩,0,0,le_rfl,?_⟩
  intro n _ _
  have hs : sumaMalla a p n = c := by
    unfold sumaMalla
    rw [sum_eq_single_of_mem (0:ℕ) (mem_range.mpr (Nat.succ_pos _))]
    · simp [a]
    · intro i _ hi
      simp [a,hi]
  simp [hs]

theorem mas (hf : Serie f) (hg : Serie g) : Serie (fun n => f n + g n) := by
  intro p
  obtain ⟨a,ha⟩ := hf p
  obtain ⟨b,hb⟩ := hg p
  refine ⟨fun i n => a i n + b i n,fun i hi => juntaCiclica (ha.1 i hi) (hb.1 i hi),?_⟩
  have hh := sumarError ha.2 hb.2
  convert hh using 1
  funext n
  simp only [sumaMalla,add_div,sum_add_distrib]
  ring

/-- Multiplicación por pliegue triangular. El error exterior usa sólo la
acotación del segundo factor y cada término interior usa el corte p−i. -/
theorem por (hf : Serie f) (hg : Serie g) : Serie (fun n => f n * g n) := by
  intro p
  obtain ⟨a,ha⟩ := hf p
  obtain ⟨b,hb⟩ := hg p
  let G : ℕ → ℕ → ℝ := fun i n => a i n * g n
  have he : ErrorO (p+1) (fun n => f n * g n - sumaMalla G p n) := by
    have hu : Mallas (fun _ => g) := fun _ _ => hg
    obtain ⟨B,M,hB,hg'⟩ := filaAcotada hu 1 le_rfl
    obtain ⟨C,N,hC,hf'⟩ := ha.2
    refine ⟨C*B,max N M,mul_nonneg hC hB,?_⟩
    intro n hn hp
    have hb' : |g n| ≤ B := by simpa using hg' n (le_of_max_le_right hn) hp
    have hs : sumaMalla G p n = sumaMalla a p n * g n := by
      unfold sumaMalla
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      exact (div_mul_eq_mul_div _ _ _).symm
    dsimp only
    rw [hs,← sub_mul,abs_mul,← div_mul_eq_mul_div]
    exact mul_le_mul (hf' n (le_of_max_le_left hn) hp) hb' (abs_nonneg _) (by positivity)
  have hp (i : ℕ) (hi : i ≤ p) :
      Corte (G i) (fun s n => a i n * b s n) (p-i) :=
    escalaCorte (ha.1 i hi) (truncacionCorte hb (Nat.sub_le p i))
  exact ⟨_,corteProductoPorMomentos (a := fun i s n => a i n * b s n) he hp⟩

theorem suma {ι : Type} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ s, Serie (u i)) : Serie (fun n => ∑ i ∈ s, u i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using constante 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact mas (hu i (mem_insert_self _ _)) (ih (fun j hj => hu j (mem_insert_of_mem hj)))

theorem sumaLista {ι : Type} (s : List ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ s, Serie (u i)) :
    Serie (fun n => (s.map (fun i => u i n)).sum) := by
  induction s with
  | nil => simpa using constante 0
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact mas (hu i (by simp)) (ih (fun j hj => hu j (List.mem_cons_of_mem i hj)))

theorem productoLista (s : List ℕ) (u : ℕ → ℕ → ℝ)
    (hu : ∀ i ∈ s, Serie (u i)) :
    Serie (fun n => (s.map (fun i => u i n)).prod) := by
  induction s with
  | nil => simpa using constante 1
  | cons i s ih =>
    simp only [List.map_cons,List.prod_cons]
    exact por (hu i (by simp)) (ih (fun j hj => hu j (List.mem_cons_of_mem i hj)))

theorem partesPositivas : ∀ (v j : ℕ), ∀ c ∈ composiciones v j, ∀ i ∈ c, 1 ≤ i
  | 0, j, c, hc, i, hi => by
      simp only [composiciones] at hc
      split_ifs at hc <;> simp_all
  | v+1,j,c,hc,i,hi => by
      simp only [composiciones,List.mem_flatMap,List.mem_range,List.mem_map] at hc
      obtain ⟨a,_,l,hl,rfl⟩ := hc
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.succ_pos _
      · exact partesPositivas v _ l hl i hi

/-- Normalización de U y de V por separado y de todos los productos de V.
El caso i = 0 no requiere hipótesis porque las partes son positivas. -/
theorem serieB (hd : MallasDiagramas) (j : ℕ) (hj : 1 ≤ j) :
    Serie (fun n => (n:ℝ)^j * B j (Tfis Λlazos n)) := by
  let T : ℕ → Tablero := Tfis Λlazos
  have hu : Serie (fun n => (n:ℝ)^j * U j (T n)) := by
    obtain ⟨s,hs,hU⟩ := rd_U j
    simp only [hU,mul_sum]
    apply suma s (fun D n => (n:ℝ)^j * ReinasCoste.valor (T n) D)
    intro D hD
    obtain ⟨hv,hc,_,hj'⟩ := (hs D).mp hD
    exact hd j hj D hv hc hj'
  have hv (i : ℕ) (hi : 1 ≤ i) : Serie (fun n => (n:ℝ)^i * V i (T n)) := by
    obtain ⟨s,hs,hV⟩ := rd_V i
    simp only [hV,mul_sum]
    apply suma s (fun D n => (n:ℝ)^i * ReinasCoste.valor (T n) D)
    intro D hD
    obtain ⟨hD',hc,_,hi'⟩ := (hs D).mp hD
    exact hd i hi D hD' hc hi'
  let term := fun (v n : ℕ) => (n:ℝ)^j * (((-1:ℝ)^(v-1)/(v:ℝ)) *
    ((composiciones v j).map fun c => (c.map fun i => V i (T n)).prod).sum)
  have ht (v : ℕ) : Serie (term v) := by
    let u := fun (c : List ℕ) (n : ℕ) => (n:ℝ)^j * (c.map fun i => V i (T n)).prod
    have hc (c : List ℕ) (h : c ∈ composiciones v j) : Serie (u c) := by
      have e : u c = fun n : ℕ => (c.map fun i => (n:ℝ)^i * V i (T n)).prod := by
        funext n
        unfold u
        rw [← rd_comp_sum v j c h, rd_pow_prod]
      rw [e]
      exact productoLista c (fun i n => (n:ℝ)^i * V i (T n))
        (fun i hi => hv i (partesPositivas v j c h i hi))
    have hs := por (constante ((-1:ℝ)^(v-1)/(v:ℝ))) (sumaLista (composiciones v j) u hc)
    convert hs using 1
    funext n
    unfold term
    rw [mul_left_comm,← List.sum_map_mul_left]
  change Serie (fun n => (n:ℝ)^j * B j (T n))
  simp only [B,mul_add,mul_sum]
  exact mas hu (suma (Icc 1 j) term (fun v _ => ht v))

end PuenteMalla

/-- Puente condicional. La suma no exige un periodo global prefijado ni una
estimación uniforme al variar el grado o la precisión. -/
theorem mallasDesdeDiagramas :
    Mallas (estacionarios Efis Lfis bfis) → MallasDiagramas → Mallas (juntaFis Λlazos) := by
  intro he hd j hj
  exact PuenteMalla.mas (he j hj) (PuenteMalla.serieB hd j hj)

end
end ReinasPuente

