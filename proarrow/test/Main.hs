{-# LANGUAGE AllowAmbiguousTypes #-}

module Main where

import Test.Tasty (defaultMain, testGroup)
import Prelude

import Examples.CCC qualified as CCC
import Examples.Cbpv qualified as Cbpv
import Examples.Circuit qualified as Circuit
import Examples.CircuitRewrite qualified as CircuitRewrite
import Examples.CustomLaws qualified as CustomLaws
import Examples.Database qualified as Database
import Examples.Einsum qualified as Einsum
import Examples.FRP qualified as FRP
import Examples.Free qualified as FreeExample
import Examples.Graph qualified as Graph
import Examples.HypergraphRewrite qualified as LawRewriting
import Examples.IntComposition qualified as IntComposition
import Examples.InteractionCombinators qualified as InteractionCombinators
import Examples.KnuthBendix.Bimonoid qualified as Bimonoid
import Examples.KnuthBendix.Codec qualified as Codec
import Examples.KnuthBendix.FinSet qualified as FinSetRewrite
import Examples.KnuthBendix.Frobenius qualified as Frobenius
import Examples.KnuthBendix.KanExtension qualified as KanExtension
import Examples.KnuthBendix.KanPushout qualified as KanPushout
import Examples.KnuthBendix.MatrixDiagrams qualified as MatrixDiagrams
import Examples.KnuthBendix.MonoidDiagrams qualified as MonoidDiagrams
import Examples.KnuthBendix.Simplex qualified as SimplexRewrite
import Examples.Learning qualified as Learning
import Examples.LinearLogic qualified as LinearLogic
import Examples.OpenGames qualified as OpenGames
import Examples.OpenGames.Auction qualified as Auctions
import Examples.OpticDiagrams qualified as OpticDiagrams
import Examples.Parallel qualified as Parallel
import Examples.Probabilistic qualified as Probabilistic
import Examples.Sequent.DuoidalCuts qualified as DuoidalCuts
import Examples.Sequent.Fin qualified as Fin
import Examples.Sequent.Jermaine qualified as Jermaine
import Examples.Sessions qualified as Sessions
import Examples.SimplyTypedLambdaCalculus qualified as STLC
import Examples.Squares qualified as SquarePrograms
import Examples.Toffoli qualified as Toffoli
import Examples.UntypedLambdaCalculus qualified as ULC
import Examples.Vitrea qualified as Vitrea
import Examples.ZXRewrite qualified as ZXRewrite
import Props.Bool qualified as Bool
import Props.Circuit qualified as CircuitLaws
import Props.Closed qualified as Closed
import Props.ContractionOrder qualified as ContractionOrder
import Props.Cospan qualified as Cospan
import Props.Cost qualified as Cost
import Props.Cps qualified as Cps
import Props.DPO qualified as DPO
import Props.Diff qualified as Diff
import Props.Discrete qualified as Discrete
import Props.Dot qualified as Dot
import Props.Einsum qualified as EinsumProps
import Props.FinHask qualified as FinHask
import Props.FinRel qualified as FinRel
import Props.FinSet qualified as FinSet
import Props.Finitary qualified as Finitary
import Props.Finitary.Graph qualified as FinitaryGraph
import Props.Free qualified as Free
import Props.Hask qualified as Hask
import Props.HypergraphRewrite qualified as HypergraphRewrite
import Props.HypergraphRewrite.Completion qualified as HypergraphCompletion
import Props.IntConstruction qualified as IntConstruction
import Props.Kleisli qualified as Kleisli
import Props.KnuthBendix qualified as KnuthBendix
import Props.Mat qualified as Mat
import Props.OpenGame qualified as OpenGameLaws
import Props.OpenHypergraph qualified as OpenHypergraph
import Props.Optic.FinRel qualified as OpticFinRel
import Props.Optic.Hask qualified as Optic
import Props.Optic.Linear qualified as OpticLinear
import Props.Ordinal qualified as Ordinal
import Props.Paths qualified as Paths
import Props.PointedHask qualified as PointedHask
import Props.Probability qualified as Probability
import Props.Pure qualified as Pure
import Props.Sequent qualified as Sqt
import Props.Sheaf qualified as Sheaf
import Props.Sheaf.Chain qualified as SheafChain
import Props.Sheaf.Collage qualified as SheafCollage
import Props.Simplex qualified as Simplex
import Props.Simulator qualified as Simulator
import Props.Span qualified as Span
import Props.Squares qualified as Squares
import Props.Strictified qualified as Strictified
import Props.Svg qualified as Svg
import Props.TensorNetwork qualified as TensorNetwork
import Props.ZX qualified as ZX

main :: IO ()
main =
  defaultMain $
    testGroup
      "tests"
      [ testGroup
          "Proarrow"
          [ Bool.test
          , Probability.test
          , CircuitLaws.test
          , Closed.test
          , Discrete.test
          , Cospan.test
          , OpenHypergraph.test
          , OpenGameLaws.test
          , Cost.test
          , DPO.test
          , HypergraphRewrite.test
          , HypergraphCompletion.test
          , KnuthBendix.test
          , Dot.test
          , FinHask.test
          , FinRel.test
          , IntConstruction.test
          , FinSet.test
          , Finitary.test
          , FinitaryGraph.test
          , Free.test
          , Hask.test
          , Pure.test
          , Kleisli.test
          , Cps.test
          , Mat.test
          , Optic.test
          , OpticLinear.test
          , OpticFinRel.test
          , Ordinal.test
          , Paths.test
          , PointedHask.test
          , Sheaf.test
          , SheafChain.test
          , SheafCollage.test
          , Simplex.test
          , Simulator.test
          , EinsumProps.test
          , Sqt.test
          , Strictified.test
          , Squares.test
          , Span.test
          , Svg.test
          , TensorNetwork.test
          , ContractionOrder.test
          , Diff.test
          , ZX.test
          ]
      , testGroup
          "Examples"
          [ Auctions.test
          , CustomLaws.test
          , CCC.test
          , Database.test
          , Einsum.test
          , FRP.test
          , FreeExample.test
          , Graph.test
          , LawRewriting.test
          , Codec.test
          , KanExtension.test
          , KanPushout.test
          , SimplexRewrite.test
          , FinSetRewrite.test
          , MonoidDiagrams.test
          , Bimonoid.test
          , MatrixDiagrams.test
          , Frobenius.test
          , STLC.test
          , ULC.test
          , InteractionCombinators.test
          , IntComposition.test
          , LinearLogic.test
          , Learning.test
          , Probabilistic.test
          , OpticDiagrams.test
          , OpenGames.test
          , Parallel.test
          , DuoidalCuts.test
          , Fin.test
          , Jermaine.test
          , Sessions.test
          , SquarePrograms.test
          , Cbpv.test
          , Circuit.test
          , CircuitRewrite.test
          , Toffoli.test
          , Vitrea.test
          , ZXRewrite.test
          ]
      ]
